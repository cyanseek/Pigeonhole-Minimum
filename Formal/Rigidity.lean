import Budget
import Minimum

/-! The complete characterization of the equality case for n ≥ 3. -/
open Finset
open scoped Classical
namespace CoverBound.System
noncomputable section
variable {C V : Type*} (G : System C V) (S : Finset C) (U : Finset V)

def support := (G.arcs S U).image fun e => e.2.1

lemma support_in : G.support S U ⊆ U := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  exact ((G.mem_arcs S U).mp he).2.1

lemma support_size (n : ℤ) (hn : n = (S.card : ℤ)) (hn3 : 3 ≤ n)
    (hm : G.mass S U = n^2*(n+1)) (bad : ¬G.covers S U) :
    (G.support S U).card = S.card+1 := by
  have count : ∑ v ∈ G.support S U, G.D S U v = (G.support S U).card * n^2 := by
    have h : ∀ v ∈ G.support S U, G.D S U v = n^2 := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      exact (G.rigid_arcs S U n hn hn3 hm bad e he).1
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  have eq : ∑ v ∈ G.support S U, G.D S U v = G.mass S U := by
    let f : V → ℤ := fun v => if v ∈ G.support S U then 1 else 0
    have a := G.sum_first S U f
    have z : ∀ e ∈ G.arcs S U, f e.2.1 = 1 :=
      fun e he => if_pos (mem_image_of_mem _ he)
    rw [sum_congr rfl z,sum_const,nsmul_eq_mul,mul_one] at a
    have h : U.filter (fun u => u ∈ G.support S U) = G.support S U := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (G.support_in S U)]
    simp only [f,ite_mul,one_mul,zero_mul,← sum_filter,h] at a
    exact a.symm
  rw [count,hm,mul_comm (n^2)] at eq
  have np : n^2 ≠ 0 := pow_ne_zero _ (by omega)
  have h := mul_right_cancel₀ np eq
  omega

lemma d_full (n : ℤ) (hn : n = (S.card : ℤ)) (hn3 : 3 ≤ n)
    (hm : G.mass S U = n^2*(n+1)) (bad : ¬G.covers S U)
    (i : C) (hi : i ∈ S) (u : V) (hu : u ∈ G.support S U) :
    G.d U i u = n := by
  have mem := G.support_in S U hu
  have lift : ∀ a ∈ S, ∀ b ∈ S, G.near U a u ⊆ G.near U b u := by
    intro a ha b hb v hv
    obtain ⟨vu,e⟩ := mem_filter.mp hv
    have h : (a,u,v) ∈ G.arcs S U := (G.mem_arcs S U).mpr ⟨ha,mem,vu,e⟩
    exact mem_filter.mpr ⟨vu,(G.rigid_arcs S U n hn hn3 hm bad _ h).2 b hb⟩
  have equal : ∀ j ∈ S, G.d U j u = G.d U i u := by
    intro j hj
    rw [d,d,Subset.antisymm (lift j hj i hi) (lift i hi j hj)]
  have delta : G.D S U u = n^2 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact (G.rigid_arcs S U n hn hn3 hm bad _ he).1
  rw [D,sum_congr rfl equal,sum_const,nsmul_eq_mul,← hn,pow_two] at delta
  exact mul_left_cancel₀ (show n ≠ 0 by omega) delta

def common (A : Finset V) : Prop :=
  A ⊆ U ∧ A.card = S.card+1 ∧ ∀ i ∈ S, ∀ u ∈ U, ∀ v ∈ U,
      G.edge i u v ↔ u ∈ A ∧ v ∈ A ∧ u ≠ v

theorem rigid (many : 3 ≤ S.card)
    (hm : G.mass S U = (S.card : ℤ)^2 * ((S.card : ℤ)+1)) (bad : ¬G.covers S U) :
    G.common S U (G.support S U) := by
  have hn : (3 : ℤ) ≤ S.card := by omega
  have size := G.support_size S U _ rfl hn hm bad
  refine ⟨G.support_in S U,size,?_⟩
  intro i hi u hu v hv
  have pair : ∀ w ∈ U, G.edge i u w → u ∈ G.support S U ∧ w ∈ G.support S U ∧ u ≠ w := by
    intro w hw e
    have arc : (i,u,w) ∈ G.arcs S U := (G.mem_arcs S U).mpr ⟨hi,hu,hw,e⟩
    exact ⟨mem_image_of_mem (fun e : Arc C V => e.2.1) arc,
           mem_image_of_mem (fun e : Arc C V => e.2.1) (G.swap_mem S U arc),
           fun eq => G.loop (eq ▸ e)⟩
  refine ⟨pair v hv,?_⟩
  rintro ⟨us,vs,uv⟩
  have deg := G.d_full S U _ rfl hn hm bad i hi u us
  have near : G.near U i u ⊆ (G.support S U).erase u := by
    intro w hw
    obtain ⟨wu,e⟩ := mem_filter.mp hw
    obtain ⟨_,ws,ne⟩ := pair w wu e
    exact mem_erase.mpr ⟨ne.symm,ws⟩
  have eq : G.near U i u = (G.support S U).erase u := by
    apply eq_of_subset_of_card_le near
    rw [card_erase_of_mem us,size]
    unfold d at deg
    omega
  have : v ∈ G.near U i u := eq.symm ▸ mem_erase.mpr ⟨uv.symm,vs⟩
  exact (mem_filter.mp this).2

lemma common_blocks (A : Finset V) (common : G.common S U A) : ¬G.covers S U := by
  obtain ⟨au,size,all⟩ := common
  rintro ⟨I,ind,cov⟩
  have na : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := na
  obtain ⟨first,_,_⟩ := cov a (au ha)
  have choose : ∀ p, ∃ i, p ∈ A → i ∈ S ∧ p ∈ I i := by
    intro p
    by_cases h : p ∈ A
    · obtain ⟨i,hi,mem⟩ := cov p (au h)
      exact ⟨i,fun _ => ⟨hi,mem⟩⟩
    exact ⟨first,fun e => (h e).elim⟩
  let f := fun p => Classical.choose (choose p)
  have hf : ∀ p ∈ A, f p ∈ S ∧ p ∈ I (f p) := fun p => Classical.choose_spec (choose p)
  have impossible : A.card ≤ S.card := by
    apply card_le_card_of_injOn f
    · exact fun p hp => (hf p hp).1
    · intro p hp q hq eq
      obtain ⟨hi,pI⟩ := hf p hp
      have qI := (hf q hq).2
      change f p = f q at eq
      rw [← eq] at qI
      by_contra ne
      exact ind _ hi pI qI ((all _ hi _ (au hp) _ (au hq)).mpr ⟨hp,hq,ne⟩)
  omega

theorem equality_iff (many : 3 ≤ S.card)
    (hm : G.mass S U = (S.card : ℤ)^2 * ((S.card : ℤ)+1)) :
    ¬G.covers S U ↔ ∃ A, G.common S U A :=
  ⟨fun bad => ⟨_,G.rigid S U many hm bad⟩,
   fun ⟨A,h⟩ => G.common_blocks S U A h⟩

end
end CoverBound.System
#print axioms CoverBound.System.equality_iff
