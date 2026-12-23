import Degrees

/-! Missing edges force strict surplus at equality when there are at
least three colors. All variables and inequalities here are integral. -/
open Finset
open scoped Classical
namespace CoverBound.System
noncomputable section
variable {C V : Type*} (G : System C V) (S : Finset C) (U : Finset V)

def surplus (n : ℤ) (i : C) (u v : V) :=
  n * (G.cost U i (n+1) u v + G.cost U i (n+1) v u) - 2*n*(n+1) -
    (G.adj S U n i u + G.adj S U n i v)

def extra (n : ℤ) (e : Arc C V) :=
  ∑ i ∈ S.erase e.1, G.surplus S U n i e.2.1 e.2.2

lemma eta_sum (n : ℤ) (hn : n = (S.card : ℤ))
    {j : C} {u v : V} (hj : j ∈ S) (edge : G.edge j u v) :
    ∑ i ∈ S.erase j, (if G.edge i u v then (0:ℤ) else 1)
      = n - G.multiplicity S u v := by
  have h : ∀ i : C, (if G.edge i u v then (0:ℤ) else 1) =
      1 - (if G.edge i u v then (1:ℤ) else 0) := by
    intro i; split <;> norm_num
  have a := sum_erase_add S (fun i => if G.edge i u v then (0:ℤ) else 1) hj
  rw [if_pos edge,add_zero] at a
  rw [a]
  simp only [h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,
             multiplicity,hn]

lemma surplus_pair (n : ℤ) (hn : n = (S.card : ℤ)) {e : Arc C V}
    (he : e ∈ G.arcs S U) :
    (n-1) * (2*n^2 - G.D S U e.2.1 - G.D S U e.2.2)
       - 2*n*(n - G.multiplicity S e.2.1 e.2.2) ≤ G.extra S U n e := by
  obtain ⟨hj,hu,hv,edge⟩ := (G.mem_arcs S U).mp he
  have h : ∀ i ∈ S.erase e.1, 2*n^2 - G.D S U e.2.1 - G.D S U e.2.2 -
      2*n*(if G.edge i e.2.1 e.2.2 then (0:ℤ) else 1) ≤
      G.surplus S U n i e.2.1 e.2.2 := by
    intro i _
    have a := G.cost_bound U i (n+1) e.2.1 e.2.2 hv
    have b := G.cost_bound U i (n+1) e.2.2 e.2.1 hu
    have sym : G.edge i e.2.2 e.2.1 ↔ G.edge i e.2.1 e.2.2 :=
      ⟨fun x => G.symm x,fun x => G.symm x⟩
    rw [if_congr sym rfl rfl] at b
    have nn : 0 ≤ n := by rw [hn]; positivity
    unfold surplus adj
    linarith only [mul_le_mul_of_nonneg_left (add_le_add a b) nn]
  have a := sum_le_sum h
  have card : ((S.erase e.1).card : ℤ) = n-1 := by
    have pos := card_pos.mpr (show S.Nonempty from ⟨_,hj⟩)
    rw [card_erase_of_mem hj]; omega
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul,card,← mul_sum,
      G.eta_sum S n hn hj edge] at a
  exact a

lemma gap_one (n q d : ℤ) (hn : 3 ≤ n) (hq : 1 ≤ q)
    (weak : n*(n+1)-2*q ≤ 2*d)
    (strong : q = 1 → n*(n+1)-2*q+4 ≤ 2*d) :
    0 < (n-1)*d - 2*n*(n-q) := by
  have np : 0 < n := by omega
  have p : 0 < n-1 := by omega
  have y : 0 ≤ n-3 := by omega
  have pos : 0 < n*(n-1)*(n-3)+4 := by positivity
  by_cases one : q = 1
  · linarith only [one,y,pos,mul_le_mul_of_nonneg_left (strong one) p.le,
        congrArg (fun a => n*a) one]
  have ext : 0 ≤ (2*n+2)*(q-2) := mul_nonneg (by omega) (by omega)
  linarith only [pos,ext,mul_le_mul_of_nonneg_left weak p.le]

lemma rare_pair (n : ℤ) (hn : n = (S.card : ℤ)) (hn3 : 3 ≤ n)
    (bad : ¬G.covers S U) {u v : V}
    (one : G.multiplicity S u v = 1) :
    ∃ i ∈ S, ¬G.edge i u v ∧ 4 ≤ G.mass {i} (U \ {u,v}) := by
  have card := card_filter_add_card_filter_not (s:=S) (fun i => G.edge i u v)
  unfold multiplicity at one
  have many : 1 < (S.filter fun i => ¬ G.edge i u v).card := by omega
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp many
  obtain ⟨is,ni⟩ := mem_filter.mp hi
  obtain ⟨js,nj⟩ := mem_filter.mp hj
  have ind : G.independent j {u,v} := by
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact G.loop
    · exact nj
    · exact fun h => nj (G.symm h)
    · exact G.loop
  have a : ¬G.covers (S.erase j) (U \ {u,v}) := fun h => bad (G.step S U js ind h)
  exact ⟨i,is,ni,G.two_edges _ _ (by rw [card_erase_of_mem js];omega)
    a (mem_erase.mpr ⟨ij,is⟩)⟩

lemma gap (n : ℤ) (hn : n = (S.card : ℤ)) (hn3 : 3 ≤ n)
    (hm : G.mass S U = n^2*(n+1)) (bad : ¬G.covers S U) {e : Arc C V}
    (he : e ∈ G.arcs S U) {i : C} (hi : i ∈ S) (no : ¬G.edge i e.2.1 e.2.2) :
    0 < G.extra S U n e := by
  obtain ⟨hj,hu,hv,edge⟩ := (G.mem_arcs S U).mp he
  have ne : e.2.1 ≠ e.2.2 := fun h => G.loop (h ▸ edge)
  have hr := G.resid S U n hn bad
  apply lt_of_lt_of_le _ (G.surplus_pair S U n hn he)
  apply gap_one _ _ _ hn3
  · have nz := card_pos.mpr (show (S.filter (fun j => G.edge j e.2.1 e.2.2)).Nonempty
                             from ⟨e.1,mem_filter.mpr ⟨hj,edge⟩⟩)
    unfold multiplicity
    omega
  · have a := G.delta_pair S U n hm hr hi hu hv ne no
    have nn : (0:ℤ) ≤ G.mass {i} (U \ {e.2.1,e.2.2}) := by unfold mass; positivity
    linarith
  · intro one
    obtain ⟨k,hk,nk,m⟩ := G.rare_pair S U n hn hn3 bad one
    linarith [G.delta_pair S U n hm hr hk hu hv ne nk]

end
end CoverBound.System
