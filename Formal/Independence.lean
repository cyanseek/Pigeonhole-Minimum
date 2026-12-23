import Palette

/-! A deterministic bound on coverage by one independent set. -/
open Finset
open scoped Classical
namespace CoverBound.System
noncomputable section
variable {C V : Type*} (G : System C V) (S : Finset C) (U : Finset V) (i : C)

def block (u v : V) : Finset V := insert u (insert v (G.near U i u))
def cost (N : ℤ) (u v : V) := 2*N - ((G.block U i u v).card : ℤ)

lemma cost_bound (N : ℤ) (u v : V) (hv : v ∈ U) :
    2*N - 1 - G.d U i u - (if G.edge i u v then 0 else 1)
      ≤ G.cost U i N u v := by
  have h : ((insert u (insert v (G.near U i u))).card : ℤ)
      ≤ ((insert v (G.near U i u)).card : ℤ) + 1 := by
    exact_mod_cast card_insert_le _ _
  unfold cost block d
  by_cases a : G.edge i u v
  · rw [if_pos a]
    rw [insert_eq_of_mem (show v ∈ G.near U i u from mem_filter.mpr ⟨hv,a⟩)] at h ⊢
    linarith
  · rw [if_neg a]
    have b : ((insert v (G.near U i u)).card : ℤ) ≤ ((G.near U i u).card : ℤ)+1 := by
      exact_mod_cast card_insert_le _ _
    linarith

theorem independent_gain (N : ℤ) :
    ∃ I : Finset V, G.independent i I ∧
      ∑ e ∈ G.arcs S U, (G.cost U i N e.2.1 e.2.2 + G.cost U i N e.2.2 e.2.1)
        ≤ N^2 * (G.mass S U - G.mass S (U \ I)) := by
  let A := G.arcs S U
  let a : Arc C V → V := fun e => e.2.1
  let B : Arc C V → Finset V := fun e => G.block U i e.2.1 e.2.2
  have ha : ∀ e ∈ A, a e ∈ B e := by
    intro e _
    exact mem_insert_self _ _
  have hs : ∀ e ∈ A, B e ⊆ U := by
    intro e he
    obtain ⟨_,b,c,_⟩ := (G.mem_arcs S U).mp he
    exact insert_subset_iff.mpr ⟨b,insert_subset_iff.mpr ⟨c,filter_subset _ _⟩⟩
  obtain ⟨P,hp,hcomp,hcost⟩ := peel U A a B N ha hs
  let I := P.image a
  have hind : G.independent i I := by
    intro u hu v hv h
    obtain ⟨p,pp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,pq,rfl⟩ := mem_image.mp hv
    have fa : a p ∈ U := hs p (hp pp) (ha p (hp pp))
    have fb : a q ∈ U := hs q (hp pq) (ha q (hp pq))
    have eq : a p = a q := hcomp p pp q pq
      (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨fa,G.symm h⟩)))
      (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨fb,h⟩)))
    exact G.loop (eq ▸ h)
  have hb : ∀ e ∈ A, e ∈ P → flip e ∉ P := by
    intro e he h1 h2
    have eq : e.2.1 = e.2.2 := hcomp e h1 (flip e) h2
      (mem_insert_of_mem (mem_insert_self _ _))
      (mem_insert_of_mem (mem_insert_self _ _))
    have hedge := ((G.mem_arcs S U).mp he).2.2.2
    exact G.loop (eq ▸ hedge)
  let z (e : Arc C V) : ℤ := if e ∈ P then 1 else 0
  have count : (∑ e ∈ A, z e) = (P.card : ℤ) := by
    simp only [z,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hp]
  have bound : (∑ e ∈ A, (z e + z (flip e))) +
      (∑ e ∈ A, if e.2.1 ∉ I ∧ e.2.2 ∉ I then (1:ℤ) else 0) ≤
      ∑ _ ∈ A, (1:ℤ) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e he
    by_cases h1 : e ∈ P
    · have yes : e.2.1 ∈ I := mem_image_of_mem _ h1
      simp [z,h1,hb e he h1,yes]
    by_cases h2 : flip e ∈ P
    · have yes : e.2.2 ∈ I := mem_image_of_mem a h2
      simp [z,h1,h2,yes]
    simp only [z,if_neg h1,if_neg h2]
    split <;> norm_num
  change (∑ e ∈ G.arcs S U, (z e + z (flip e))) + _ ≤ _ at bound
  have lower : 2 * (P.card : ℤ) ≤ G.mass S U - G.mass S (U \ I) := by
    dsimp only [A] at count bound
    rw [sum_add_distrib,G.swap_sum S U z,count,sum_boole,G.arcs_rest S U I,
        sum_const, nsmul_eq_mul,mul_one] at bound
    unfold mass
    linarith
  refine ⟨I,hind,?_⟩
  have flipcost : (∑ e ∈ G.arcs S U, G.cost U i N e.2.2 e.2.1) =
      ∑ e ∈ G.arcs S U, G.cost U i N e.2.1 e.2.2 :=
    G.swap_sum S U (fun e => G.cost U i N e.2.1 e.2.2)
  rw [sum_add_distrib,flipcost]
  change (∑ e ∈ G.arcs S U, G.cost U i N e.2.1 e.2.2) ≤ _ at hcost
  linarith [mul_le_mul_of_nonneg_left lower (sq_nonneg N)]

end
end CoverBound.System
