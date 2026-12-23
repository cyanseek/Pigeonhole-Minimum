import Incidence
import Cooperative
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

/-! Real-valued models. S indexes holes, U pigeons, D the retained demands.
B j lists pigeons whose binary declaration in hole j is relaxed.
Explicit bounds on relaxed cells are selected separately. -/
open Finset
open scoped Classical
namespace CoverBound
noncomputable section
variable {H P : Type*}

def Fits (S : Finset H) (U D : Finset P) (G : System H P)
    (B L R : H → Finset P) (x : P → H → ℝ) : Prop :=
  (∀ p ∈ D, 1 ≤ ∑ j ∈ S, x p j) ∧
  (∀ j ∈ S, ∀ p ∈ U, ∀ q ∈ U, G.edge j p q → x p j + x q j ≤ 1) ∧
  (∀ p ∈ U, ∀ j ∈ S, p ∉ B j → x p j = 0 ∨ x p j = 1) ∧
  (∀ p ∈ U, ∀ j ∈ S, p ∈ L j → 0 ≤ x p j) ∧
  (∀ p ∈ U, ∀ j ∈ S, p ∈ R j → x p j ≤ 1)

def Unsat (S : Finset H) (U D : Finset P) (G : System H P)
    (B L R : H → Finset P) := ¬ ∃ x, Fits S U D G B L R x

variable (S : Finset H) (U D : Finset P) (G : System H P) (B L R : H → Finset P)

lemma distribute {A : Finset P} {T : Finset H} (ns : S.Nonempty)
    (h : A.card ≤ T.card) :
    ∃ f : P → H, (∀ p ∈ A, f p ∈ T) ∧
      ∀ p ∈ A, ∀ q ∈ A, f p = f q → p = q := by
  have h' : Fintype.card (↥A) ≤ Fintype.card (↥T) := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h'
  obtain ⟨j,_⟩ := ns
  refine ⟨fun p => if h : p ∈ A then (e ⟨p,h⟩).val else j, ?_, ?_⟩
  · intro p hp
    simp only [dif_pos hp]
    exact (e ⟨p,hp⟩).property
  · intro p hp q hq
    simp only [dif_pos hp,dif_pos hq]
    exact fun he => congrArg Subtype.val (e.injective (Subtype.ext he))

lemma from_independent (I : H → Finset P) (ind : ∀ j ∈ S, G.independent j (I j))
    (cover : ∀ p ∈ D, ∃ j ∈ S, p ∈ I j) : ∃ x, Fits S U D G B L R x := by
  let x : P → H → ℝ := fun p j => if p ∈ I j then 1 else 0
  have nz : ∀ p j, 0 ≤ x p j := by
    intro p j
    dsimp [x]
    split <;> norm_num
  refine ⟨x,?_,?_,?_,fun p _ j _ _ => nz p j,?_⟩
  · intro p hp
    obtain ⟨j,hj,pj⟩ := cover p hp
    have a := single_le_sum (s:=S) (f:=x p) (fun j _ => nz p j) hj
    simpa [x,pj] using a
  · intro j hj p _ q _ edge
    by_cases hp : p ∈ I j
    · have nq : q ∉ I j := fun h => ind j hj hp h edge
      simp [x,hp,nq]
    by_cases hq : q ∈ I j <;> simp [x,hp,hq]
  · intro p _ j _ _
    by_cases h : p ∈ I j <;> simp [x,h]
  · intro p _ j _ _
    by_cases h : p ∈ I j <;> simp [x,h]

theorem demand_bound (ns : S.Nonempty) (bad : Unsat S U D G B L R) :
    S.card+1 ≤ D.card := by
  by_contra! few
  obtain ⟨f,into,inj⟩ := distribute S (A:=D) (T:=S) ns (by omega)
  apply bad
  apply from_independent S U D G B L R (fun j => D.filter fun p => f p = j)
  · intro j _ p hp q hq edge
    obtain ⟨pd,fp⟩ := mem_filter.mp hp
    obtain ⟨qd,fq⟩ := mem_filter.mp hq
    have e := inj p pd q qd (fp.trans fq.symm)
    exact G.loop (e ▸ edge)
  · exact fun p hp => ⟨f p,into p hp,mem_filter.mpr ⟨hp,rfl⟩⟩

theorem conflicts_bound (sub : D ⊆ U) (bad : Unsat S U D G B L R) :
    (S.card : ℤ)^2 * ((S.card : ℤ)+1) ≤ G.mass S U := by
  apply G.edge_bound S U
  rintro ⟨I,ind,cov⟩
  exact bad (from_independent S U D G B L R I ind fun p hp => cov p (sub hp))

lemma split_fill (ns : S.Nonempty) (sub : D ⊆ U) (T : Finset H) (ht : T ⊆ S)
    (W : Finset P) (hw : W ⊆ active B T U)
    (space : (U \ W).card ≤ (S \ T).card) : ∃ x, Fits S U D G B L R x := by
  obtain ⟨f,into,inj⟩ := distribute S ns space
  let x (p : P) (j : H) : ℝ :=
    if p ∈ W then (if j ∈ T ∧ p ∈ B j then 1/2 else 0)
    else (if f p = j then 1 else 0)
  have box : ∀ p j, 0 ≤ x p j ∧ x p j ≤ 1 := by
    intro p j
    dsimp only [x]
    split <;> split <;> norm_num
  have m : ∀ p ∈ U, ∀ j ∈ T, x p j ≤ 1/2 := by
    intro p hp j hj
    by_cases a : p ∈ W
    · simp only [x,if_pos a]
      split <;> norm_num
    have no := (mem_sdiff.mp (into p (mem_sdiff.mpr ⟨hp,a⟩))).2
    have neq : f p ≠ j := fun e => no (e.symm ▸ hj)
    norm_num [x,a,neq]
  have z : ∀ p ∈ W, ∀ j ∉ T, x p j = 0 := by
    intro p hp j hj
    simp [x,hp,hj]
  refine ⟨x,?_,?_,?_,fun p _ j _ _ => (box p j).1,fun p _ j _ _ => (box p j).2⟩
  · intro p hp
    by_cases a : p ∈ W
    · obtain ⟨j,hj,k,hk,ne,pj,pk⟩ := (mem_filter.mp (hw a)).2
      have ab : ({j,k} : Finset H) ⊆ S :=
        insert_subset_iff.mpr ⟨ht hj,singleton_subset_iff.mpr (ht hk)⟩
      have h := sum_le_sum_of_subset_of_nonneg (f:=x p) ab (fun b _ _ => (box p b).1)
      rw [sum_pair ne] at h
      have xj : x p j = 1/2 := by simp [x,a,hj,pj]
      have xk : x p k = 1/2 := by simp [x,a,hk,pk]
      rw [xj,xk] at h
      linarith
    have b := (mem_sdiff.mp (into p (mem_sdiff.mpr ⟨sub hp,a⟩))).1
    have h := single_le_sum (s:=S) (f:=x p) (fun j _ => (box p j).1) b
    simpa [x,a] using h
  · intro j _ p hp q hq e
    by_cases hj : j ∈ T
    · linarith [m p hp j hj,m q hq j hj]
    by_cases pw : p ∈ W
    · rw [z p pw j hj,zero_add]
      exact (box q j).2
    by_cases qw : q ∈ W
    · rw [z q qw j hj,add_zero]
      exact (box p j).2
    have neq : f p ≠ f q := by
      intro eq
      have he := inj p (mem_sdiff.mpr ⟨hp,pw⟩) q (mem_sdiff.mpr ⟨hq,qw⟩) eq
      exact G.loop (he ▸ e)
    by_cases a : f p = j
    · have b : f q ≠ j := fun b => neq (a.trans b.symm)
      simp [x,pw,qw,a,b]
    have xp : x p j = 0 := by simp [x,pw,a]
    rw [xp,zero_add]
    exact (box q j).2
  · intro p _ j _ no
    by_cases a : p ∈ W
    · simp [x,a,no]
    by_cases b : f p = j <;> simp [x,a,b]

theorem unsat_sparse (r : ℕ) (size : U.card = S.card+r)
    (ns : S.Nonempty) (sub : D ⊆ U) (bad : Unsat S U D G B L R) :
    sparse B S U r := by
  intro T ht
  by_contra! enough
  obtain ⟨W,hw,hwc⟩ := exists_subset_card_eq enough
  apply bad
  apply split_fill S U D G B L R ns sub T ht W hw
  have su : W ⊆ U := hw.trans (filter_subset _ _)
  rw [card_sdiff_of_subset su,card_sdiff_of_subset ht]
  omega

theorem binaries_bound (size : S.card < U.card) (ns : S.Nonempty)
    (sub : D ⊆ U) (bad : Unsat S U D G B L R) :
    (S.card-1)^2 ≤ integers B S U := by
  let r := U.card - S.card
  have sz : U.card = S.card+r := by dsimp [r]; omega
  exact integral_bound B S U r (unsat_sparse S U D G B L R r sz ns sub bad) ns sz

end
end CoverBound
