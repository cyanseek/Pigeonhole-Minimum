import Strict

/-! All covered pairs at equality occur in every color and every
nonisolated vertex has total degree n². -/
open Finset
open scoped Classical
namespace CoverBound.System
noncomputable section
variable {C V : Type*} (G : System C V) (S : Finset C) (U : Finset V)

lemma route_total (n : ℤ) :
    ∑ e ∈ G.arcs S U, G.extra S U n e =
    ∑ i ∈ S, ∑ e ∈ G.arcs (S.erase i) U, G.surplus S U n i e.2.1 e.2.2 := by
  have a : ∀ i ∈ S, ∑ e ∈ G.arcs (S.erase i) U, G.surplus S U n i e.2.1 e.2.2 =
      ∑ e ∈ G.arcs S U, if i ≠ e.1 then G.surplus S U n i e.2.1 e.2.2 else 0 := by
    intro i _
    have r : (G.arcs S U).filter (fun e => i ≠ e.1) = G.arcs (S.erase i) U := by
      ext e
      rw [mem_filter, G.mem_arcs,G.mem_arcs,mem_erase,show (i ≠ e.1) ↔ e.1 ≠ i from ⟨Ne.symm,Ne.symm⟩]
      tauto
    rw [← sum_filter,r]
  rw [sum_congr (rfl : S = S) a,sum_comm (s:=S) (t:=G.arcs S U)]
  apply sum_congr rfl
  intro e _
  have er : (S.filter fun i => i ≠ e.1) = S.erase e.1 := by
    ext i
    rw [mem_filter,mem_erase,and_comm]
  rw [← sum_filter,er]
  rfl

lemma one_budget (n : ℤ) (hn3 : 3 ≤ n) (hr : G.residual S U n)
    (i : C) (hi : i ∈ S) :
    (∑ e ∈ G.arcs (S.erase i) U, G.surplus S U n i e.2.1 e.2.2) +
    2*n*(n+1)*G.mass (S.erase i) U +
      2 * (∑ v ∈ U, G.adj S U n i v * G.D (S.erase i) U v) ≤
    n * (n+1)^2 * (G.mass (S.erase i) U - n*(n-1)^2) := by
  obtain ⟨I,hI,hw⟩ := G.independent_gain (S.erase i) U i (n+1)
  have lo := hr i hi I hI
  have b := mul_le_mul_of_nonneg_left hw (show 0 ≤ n by omega)
  have c := mul_le_mul_of_nonneg_left lo (show 0 ≤ n*(n+1)^2 from
    mul_nonneg (by omega) (sq_nonneg _))
  unfold surplus
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum, sum_const,nsmul_eq_mul,
      sum_add_distrib (f:=fun e : Arc C V => G.adj S U n i e.2.1),
      G.sum_first _ _ (G.adj S U n i),G.sum_second _ _ (G.adj S U n i)]
  unfold mass at b c ⊢
  linarith only [b,c]

lemma total_bound (n : ℤ) (hn : n = (S.card : ℤ)) (hn3 : 3 ≤ n)
    (hm : G.mass S U = n^2*(n+1)) (bad : ¬G.covers S U) :
    (∑ e ∈ G.arcs S U, G.extra S U n e) ≤ 0 := by
  have a := sum_le_sum (G.one_budget S U n hn3 (G.resid S U n hn bad))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,
      G.erase_sum,sum_const,nsmul_eq_mul,← hn,sum_comm (s:=S) (t:=U),hm] at a
  have b : 0 ≤ ∑ v ∈ U, ∑ i ∈ S, G.adj S U n i v * G.D (S.erase i) U v :=
    sum_nonneg fun v _ => G.variance S U n hn (by omega) v
  rw [G.route_total]
  linarith only [a,b]

lemma complete_or_gain (n : ℤ) (hn : n = (S.card : ℤ)) (hn3 : 3 ≤ n)
    (hm : G.mass S U = n^2*(n+1)) (bad : ¬G.covers S U) (e : Arc C V)
    (he : e ∈ G.arcs S U) :
    0 < G.extra S U n e ∨
    (0 ≤ G.extra S U n e ∧ G.D S U e.2.1 = n^2 ∧
        ∀ i ∈ S, G.edge i e.2.1 e.2.2) := by
  by_cases miss : ∃ i ∈ S, ¬G.edge i e.2.1 e.2.2
  · obtain ⟨i,hi,hno⟩ := miss
    exact Or.inl (G.gap S U n hn hn3 hm bad he hi hno)
  push Not at miss
  have a := G.surplus_pair S U n hn he
  have all : G.multiplicity S e.2.1 e.2.2 = n := by
    unfold multiplicity
    rw [filter_true_of_mem miss, ← hn]
  rw [all] at a
  obtain ⟨_,hu,hv,_⟩ := (G.mem_arcs S U).mp he
  have bound := G.single_tight S U n hn (by omega) hm.le (G.resid S U n hn bad)
  have b := bound _ hu
  have c := bound _ hv
  have pos : 0 < n-1 := by omega
  by_cases eq : G.D S U e.2.1 = n^2
  · refine Or.inr ⟨?_,eq,miss⟩
    have h : 0 ≤ (n-1)*(2*n^2-G.D S U e.2.1-G.D S U e.2.2) :=
      mul_nonneg pos.le (by linarith)
    linarith
  · apply Or.inl
    have h : 0 < (n-1)*(2*n^2-G.D S U e.2.1-G.D S U e.2.2) :=
      mul_pos pos (by omega)
    linarith

lemma rigid_arcs (n : ℤ) (hn : n = (S.card : ℤ)) (hn3 : 3 ≤ n)
    (hm : G.mass S U = n^2*(n+1)) (bad : ¬G.covers S U)
    (e : Arc C V) (he : e ∈ G.arcs S U) :
    G.D S U e.2.1 = n^2 ∧ ∀ i ∈ S, G.edge i e.2.1 e.2.2 := by
  have h := G.complete_or_gain S U n hn hn3 hm bad
  rcases h e he with strict|ok
  · have nn : ∀ a ∈ G.arcs S U, 0 ≤ G.extra S U n a := by
      intro a ha
      rcases h a ha with pos|b
      · exact pos.le
      · exact b.1
    exact (not_lt.mpr (G.total_bound S U n hn hn3 hm bad) (sum_pos' nn ⟨e,he,strict⟩)).elim
  exact ok.2

end
end CoverBound.System
