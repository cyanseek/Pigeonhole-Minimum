import Attainment

/-!
Exact minimum number of retained atoms for p > n ≥ 1.

The coordinate system is fixed. A retained binary declaration includes the
original unit interval. For a relaxed cell we may retain each endpoint
independently. The accounting function counts everything twice to avoid
division when representing a pair by two arcs.
-/
open Finset
open scoped Classical
namespace CoverBound
noncomputable section
variable {H P : Type*}
variable (S : Finset H) (U : Finset P)

def endpoints (B L R : H → Finset P) : ℕ :=
  ∑ j ∈ S, ((U ∩ B j ∩ L j).card + (U ∩ B j ∩ R j).card)

def cost2 (D : Finset P) (G : System H P) (B L R : H → Finset P) : ℤ :=
  2*(D.card : ℤ) + G.mass S U + 2*(integers B S U : ℤ) + 2*(endpoints S U B L R : ℤ)

def optimum2 (n : ℕ) : ℤ :=
  2*((n:ℤ)+1) + (n:ℤ)^2*((n:ℤ)+1) + 2*(((n-1)^2 : ℕ) : ℤ)

theorem lower (ns : S.Nonempty) (more : S.card < U.card) (D : Finset P)
    (G : System H P) (B L R : H → Finset P) (sub : D ⊆ U) (bad : Unsat S U D G B L R) :
    optimum2 S.card ≤ cost2 S U D G B L R := by
  have a : (S.card : ℤ)+1 ≤ (D.card : ℤ) := by
    exact_mod_cast demand_bound S U D G B L R ns bad
  have b := conflicts_bound S U D G B L R sub bad
  have c : (((S.card-1)^2 : ℕ) : ℤ) ≤ (integers B S U : ℤ) := by
    exact_mod_cast binaries_bound S U D G B L R more ns sub bad
  have d : 0 ≤ (endpoints S U B L R : ℤ) := by positivity
  unfold optimum2 cost2
  linarith only [a,b,c,d]

theorem tight (ns : S.Nonempty) (more : S.card < U.card) :
    ∃ (D : Finset P) (G : System H P) (B : H → Finset P),
      D ⊆ U ∧ Unsat S U D G B (fun _ => ∅) (fun _ => ∅) ∧
      D.card = S.card+1 ∧ G.mass S U = (S.card : ℤ)^2*((S.card : ℤ)+1) ∧
      integers B S U = (S.card-1)^2 := by
  obtain ⟨h,hs⟩ := ns
  obtain ⟨D,du,dc⟩ := exists_subset_card_eq (show S.card+1 ≤ U.card from more)
  have pos : 0 < S.card := card_pos.mpr ⟨h,hs⟩
  obtain ⟨A,ad,ac⟩ := exists_subset_card_eq (show S.card-1 ≤ D.card by omega)
  have two : (D \ A).card = 2 := by rw [card_sdiff_of_subset ad]; omega
  refine ⟨D,clique H D,relax_square U h A,du,?_,dc,?_,?_⟩
  · exact sharp_unsat S U D _ _ _ ⟨h,hs⟩ du 1 dc (square_sparse S U D h A two)
  · rw [clique_mass S U D du, dc, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  · rw [square_count S U h hs A (ad.trans du),ac,pow_two]

theorem minimum (ns : S.Nonempty) (more : S.card < U.card) :
    (∀ (D : Finset P) (G : System H P) (B L R : H → Finset P),
      D ⊆ U → Unsat S U D G B L R → optimum2 S.card ≤ cost2 S U D G B L R) ∧
    (∃ (D : Finset P) (G : System H P) (B L R : H → Finset P),
      D ⊆ U ∧ Unsat S U D G B L R ∧ cost2 S U D G B L R = optimum2 S.card) := by
  obtain ⟨D,G,B,sub,bad,dc,mc,bc⟩ := tight S U ns more
  refine ⟨lower S U ns more,D,G,B,fun _ => ∅,fun _ => ∅,sub,bad,?_⟩
  simp [cost2,dc,mc,bc,endpoints,optimum2]

example : optimum2 9 = 2*479 := by decide
example : optimum2 10 = 2*642 := by decide

end
end CoverBound

#print axioms CoverBound.System.edge_bound
#print axioms CoverBound.repeated
#print axioms CoverBound.integral_bound
#print axioms CoverBound.full_criterion
#print axioms CoverBound.tight
#print axioms CoverBound.minimum
