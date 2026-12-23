import Cooperative

/-! Equality analysis for the edge threshold. -/
open Finset
open scoped Classical
namespace CoverBound.System
noncomputable section
variable {C V : Type*} (G : System C V) (S : Finset C) (U : Finset V)

lemma resid (n : ℤ) (hn : n = (S.card : ℤ)) (bad : ¬G.covers S U) :
    G.residual S U n := by
  intro i hi I ind
  have r : ¬G.covers (S.erase i) (U \ I) := fun h => bad (G.step S U hi ind h)
  have a := G.edge_bound (S.erase i) (U \ I) r
  have eq : ((S.erase i).card : ℤ) = n-1 := by
    have : 0 < S.card := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi]
    omega
  rw [eq] at a
  linarith

lemma single_tight (n : ℤ) (hn : n = (S.card : ℤ)) (hn2 : 2 ≤ n)
    (hM : G.mass S U ≤ n^2*(n+1)) (hr : G.residual S U n)
    (u : V) (hu : u ∈ U) : G.D S U u ≤ n^2 := by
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
  have xp : 0 < (n-1)*(G.D S U u - n^2) :=
    mul_pos (by omega) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ n-1 by omega)]


lemma no_arcs_cover {i : C} (hi : i ∈ S) (zero : G.mass {i} U = 0) :
    G.covers S U := by
  have h0 : G.arcs {i} U = ∅ := card_eq_zero.mp (by unfold mass at zero; omega)
  refine ⟨fun j => if j = i then U else ∅,?_,fun u hu => ⟨i,hi,by simpa using hu⟩⟩
  intro j _
  dsimp only
  by_cases ji : j = i
  · rw [if_pos ji,ji]
    intro u hu v hv he
    have : (i,u,v) ∈ G.arcs {i} U := (G.mem_arcs _ _).mpr ⟨mem_singleton_self _,hu,hv,he⟩
    simp [h0] at this
  rw [if_neg ji]
  intro x hx
  exact (notMem_empty x hx).elim

lemma two_edges (many : 2 ≤ S.card) (bad : ¬G.covers S U) {i : C} (hi : i ∈ S) :
    4 ≤ G.mass {i} U := by
  have nz : G.mass {i} U ≠ 0 := fun e => bad (G.no_arcs_cover S U hi e)
  obtain ⟨e,he⟩ := (card_pos (s:=G.arcs {i} U)).mp (by unfold mass at nz; omega)
  obtain ⟨ci,hu,hv,edge⟩ := (G.mem_arcs _ _).mp he
  let u := e.2.1
  have degree : 1 ≤ G.D {i} U u := by
    have t : e.2.2 ∈ G.near U i u := mem_filter.mpr ⟨hv,mem_singleton.mp ci ▸ edge⟩
    have a := card_pos.mpr (show (G.near U i u).Nonempty from ⟨e.2.2,t⟩)
    rw [D,sum_singleton,d]
    omega
  obtain ⟨j,hj⟩ := (card_pos (s:=S.erase i)).mp (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨ne,js⟩ := mem_erase.mp hj
  have ind : G.independent j {u} := by
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    exact G.loop
  have residual : G.mass {i} (U \ {u}) ≠ 0 := by
    intro z
    have a := G.no_arcs_cover (S.erase j) (U \ {u}) (mem_erase.mpr ⟨ne.symm,hi⟩) z
    exact bad (G.step S U js ind a)
  have c := G.remove {i} U {u} (singleton_subset_iff.mpr hu)
  rw [sum_singleton,mass_one] at c
  have nn : 0 ≤ G.mass {i} (U \ {u}) := by unfold mass; positivity
  obtain ⟨t,ht⟩ := G.parity {i} (U \ {u})
  omega

def multiplicity (u v : V) : ℤ := (S.filter (fun i => G.edge i u v)).card

lemma mass_uv (u v : V) (hne : u ≠ v) :
    G.mass S {u,v} = 2 * G.multiplicity S u v := by
  have x : ∀ i : C, G.mass {i} {u,v} = if G.edge i u v then 2 else 0 := by
    intro i
    by_cases e : G.edge i u v
    · simp [mass_rows,D,d,near,filter_insert,filter_singleton,G.loop,e,G.symm e,hne]
    have f : ¬G.edge i v u := fun x => e (G.symm x)
    simp [mass_rows,D,d,near,filter_insert,filter_singleton,G.loop,e,f,hne]
  rw [G.mass_cols]
  simp only [x,← sum_filter, sum_const,nsmul_eq_mul, multiplicity,mul_comm]

lemma delta_pair (n : ℤ) (hm : G.mass S U = n^2*(n+1)) (hr : G.residual S U n)
    {i : C} (hi : i ∈ S) {u v : V} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (no : ¬G.edge i u v) :
    n*(n+1) - 2*G.multiplicity S u v + G.mass {i} (U \ {u,v}) ≤
      2*(2*n^2 - G.D S U u - G.D S U v) := by
  have ss : ({u,v} : Finset V) ⊆ U :=
    insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
  have ind : G.independent i {u,v} := by
    intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact G.loop
    · exact no
    · exact fun h => no (G.symm h)
    · exact G.loop
  have a := hr i hi {u,v} ind
  rw [G.m_erase S _ i hi,G.remove S U _ ss,G.mass_uv S u v hne,hm,sum_pair hne] at a
  linarith

end
end CoverBound.System
