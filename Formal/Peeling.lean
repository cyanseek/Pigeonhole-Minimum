import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! A deterministic first-vertex lemma. Every event has a nonempty finite
blocking set and a distinguished member. No probability library is required. -/

open Finset
open scoped Classical
namespace CoverBound

variable {V E : Type*}

def compatible (a : E → V) (B : E → Finset V) (p q : E) : Prop :=
  a p ∈ B q → a q ∈ B p → a p = a q

lemma swap_compatible {a : E → V} {B : E → Finset V} {p q : E}
    (h : compatible a B p q) : compatible a B q p :=
  fun hp hq => (h hq hp).symm

theorem peel (U : Finset V) (A : Finset E) (a : E → V) (B : E → Finset V)
    (N : ℤ) (ha : ∀ e ∈ A, a e ∈ B e) (hs : ∀ e ∈ A, B e ⊆ U) :
    ∃ P ⊆ A, (∀ p ∈ P, ∀ q ∈ P, compatible a B p q) ∧
      ∑ e ∈ A, (2 * N - ((B e).card : ℤ)) ≤ N^2 * P.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · let L := A.biUnion B
      have hl : L.Nonempty := by
        obtain ⟨e,he⟩ := hA
        exact ⟨a e, mem_biUnion.mpr ⟨e,he,ha e he⟩⟩
      have hh : ∀ e ∈ A, B e ⊆ L := fun e he _ hx =>
        mem_biUnion.mpr ⟨e,he,hx⟩
      let cost (e : E) : ℤ := 2*N - ((B e).card : ℤ)
      have hsum :
          ∑ x ∈ L, ∑ e ∈ A, (if x ∈ B e then cost e else 0) ≤
          ∑ x ∈ L, ∑ e ∈ A, (if x = a e then N^2 else 0) := by
        rw [sum_comm, sum_comm (s:=L) (t:=A)]
        apply sum_le_sum
        intro e he
        rw [sum_ite_eq', if_pos (hh e he (ha e he)), ← sum_filter]
        have eq : L.filter (fun x => x ∈ B e) = B e :=
          by rw [filter_mem_eq_inter, inter_eq_right.mpr (hh e he)]
        rw [eq, sum_const, nsmul_eq_mul]
        dsimp [cost]
        nlinarith [sq_nonneg (N - ((B e).card : ℤ))]
      obtain ⟨x,hx,hgain⟩ := exists_le_of_sum_le hl hsum
      let D := A.filter fun e => x ∈ B e
      let W := A.filter fun e => x = a e
      have hd : D ⊆ A := filter_subset _ _
      have hne : D.Nonempty := by
        obtain ⟨e,he,hx'⟩ := mem_biUnion.mp hx
        exact ⟨e,mem_filter.mpr ⟨he,hx'⟩⟩
      have hw : W ⊆ D := by
        intro e he
        obtain ⟨he,hx⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨he,hx.symm ▸ ha e he⟩
      obtain ⟨P,hP,hc,hcost⟩ := ih (A \ D) (sdiff_ssubset hd hne)
        (fun e he => ha e (mem_sdiff.mp he).1) (fun e he => hs e (mem_sdiff.mp he).1)
      have hdj : Disjoint W P := by
        apply disjoint_left.mpr
        intro e he hp
        exact (mem_sdiff.mp (hP hp)).2 (hw he)
      have hwp : ∀ w ∈ W, ∀ p ∈ P, compatible a B w p := by
        intro w hw p hp hm
        obtain ⟨hp',nd⟩ := mem_sdiff.mp (hP hp)
        exact (nd (mem_filter.mpr ⟨hp',(mem_filter.mp hw).2.symm ▸ hm⟩)).elim
      refine ⟨W ∪ P, union_subset (hw.trans hd) (hP.trans sdiff_subset), ?_, ?_⟩
      · intro p hp q hq
        rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
        · exact fun _ _ => (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
        · exact hwp p hp q hq
        · exact swap_compatible (hwp q hq p hp)
        · exact hc p hp q hq
      · rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul] at hgain
        change (∑ e ∈ D, cost e) ≤ (W.card : ℤ) * N^2 at hgain
        change (∑ e ∈ A \ D, cost e) ≤ _ at hcost
        change (∑ e ∈ A, cost e) ≤ _
        rw [← sum_sdiff hd, card_union_of_disjoint hdj, Nat.cast_add]
        linarith
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      simp [not_nonempty_iff_eq_empty.mp hA]

end CoverBound
