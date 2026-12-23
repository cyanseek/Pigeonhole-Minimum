import Independence

/-! Vertex budgets forced by an obstruction. All masses count both directions. -/
open Finset
open scoped Classical
namespace CoverBound.System
noncomputable section
variable {C V : Type*} (G : System C V) (S : Finset C) (U : Finset V)

def residual (n : ℤ) : Prop :=
  ∀ i ∈ S, ∀ I : Finset V, G.independent i I →
    n*(n-1)^2 ≤ G.mass (S.erase i) (U \ I)

lemma single_bound (n : ℤ) (hn : n = (S.card : ℤ)) (hn2 : 2 ≤ n)
    (hM : G.mass S U ≤ n^2*(n+1)-2) (hr : G.residual S U n)
    (u : V) (hu : u ∈ U) : G.D S U u ≤ n^2 - 1 := by
  have h : ∀ i ∈ S, n*(n-1)^2 ≤ G.mass (S.erase i) U -
      2 * (G.D S U u - G.d U i u) := by
    intro i hi
    have a : G.independent i {u} := by
      intro x hx y hy
      rw [mem_singleton.mp hx,mem_singleton.mp hy]
      exact G.loop
    have b := hr i hi {u} a
    rw [G.remove _ _ _ (singleton_subset_iff.mpr hu), sum_singleton,
        G.d_erase S U i hi,mass_one,add_zero] at b
    exact b
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib,erase_sum,← mul_sum,
      sum_sub_distrib,sum_const,nsmul_eq_mul,← hn] at hs
  have he : (∑ i ∈ S, G.d U i u) = G.D S U u := rfl
  rw [he] at hs
  by_contra! bad
  have xp : 0 < (n-1)*(G.D S U u - (n^2-1)) :=
    mul_pos (by omega) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ n-1 by omega)]

lemma pair_bound (n : ℤ) (hn : n = (S.card : ℤ)) (hn2 : 2 ≤ n)
    (hM : G.mass S U ≤ n^2*(n+1)-2) (hr : G.residual S U n)
    (i : C) (hi : i ∈ S) (u v : V) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (h : ¬G.edge i u v) : G.D S U u + G.D S U v ≤ 2*n^2 - 2*n + 1 := by
  have ss : ({u,v} : Finset V) ⊆ U :=
    insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
  have ind : G.independent i {u,v} := by
    intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact G.loop
    · exact h
    · exact fun huv => h (G.symm huv)
    · exact G.loop
  have ab := hr i hi {u,v} ind
  have t := G.remove {i} U _ ss
  have nz : 0 ≤ G.mass {i} (U \ {u,v}) := by unfold mass; positivity
  rw [mass_indep _ ind, sum_insert (by simpa using hne),sum_singleton] at t
  have si : ∀ x, G.D {i} U x = G.d U i x := by simp [D]
  rw [si u,si v] at t
  rw [G.remove _ _ _ ss,sum_insert (by simpa using hne),sum_singleton,
      G.d_erase S U i hi,G.d_erase S U i hi,G.m_erase S U i hi] at ab
  have a := G.tiny (S.erase i) u v hne
  have ca : ((S.erase i).card : ℤ) = n-1 := by
    have z : 0 < S.card := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi]
    omega
  rw [ca] at a
  have quad : 0 ≤ (n-2)*(n-3) := by
    by_cases eq : n = 2
    · rw [eq]; norm_num
    exact mul_nonneg (by omega) (by omega)
  linarith

def adj (n : ℤ) (i : C) (v : V) := G.D S U v - n * G.d U i v

lemma arc_bound (n : ℤ) (hn : n = (S.card : ℤ)) (hn2 : 2 ≤ n)
    (hM : G.mass S U ≤ n^2*(n+1)-2) (hr : G.residual S U n)
    (i : C) (hi : i ∈ S) (e : Arc C V) (he : e ∈ G.arcs (S.erase i) U) :
    2*n*(n+1)-1 + (G.adj S U n i e.2.1 + G.adj S U n i e.2.2) ≤
       n * (G.cost U i (n+1) e.2.1 e.2.2 + G.cost U i (n+1) e.2.2 e.2.1) := by
  obtain ⟨_,hu,hv,hed⟩ := (G.mem_arcs _ _).mp he
  have hne : e.2.1 ≠ e.2.2 := fun h => G.loop (h ▸ hed)
  have a := G.cost_bound U i (n+1) e.2.1 e.2.2 hv
  have b := G.cost_bound U i (n+1) e.2.2 e.2.1 hu
  unfold adj
  have pos : 0 ≤ n := by omega
  by_cases hh : G.edge i e.2.1 e.2.2
  · rw [if_pos hh] at a
    rw [if_pos (G.symm hh)] at b
    linarith [mul_le_mul_of_nonneg_left (add_le_add a b) pos,
              G.single_bound S U n hn hn2 hM hr _ hu,
              G.single_bound S U n hn hn2 hM hr _ hv]
  · rw [if_neg hh] at a
    rw [if_neg (fun g => hh (G.symm g))] at b
    linarith [mul_le_mul_of_nonneg_left (add_le_add a b) pos,
              G.pair_bound S U n hn hn2 hM hr i hi _ _ hu hv hne hh]

end
end CoverBound.System
