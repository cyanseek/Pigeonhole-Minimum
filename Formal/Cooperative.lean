import Accounting

/-!
A sharp edge bound for cooperative coloring. If n simple graphs on the same
vertex set have no independent cover, then the total number of ordered arcs
is at least n²(n+1). Each undirected edge contributes its two orientations.
-/
open Finset
open scoped Classical
namespace CoverBound.System
noncomputable section
variable {C V : Type*} (G : System C V) (S : Finset C) (U : Finset V)

lemma variance (n : ℤ) (hn : n = (S.card : ℤ)) (pos : 0 < n) (v : V) :
    0 ≤ ∑ i ∈ S, G.adj S U n i v * G.D (S.erase i) U v := by
  have hzero : ∑ i ∈ S, G.adj S U n i v = 0 := by
    unfold adj
    rw [sum_sub_distrib, sum_const,nsmul_eq_mul,← mul_sum,← hn]
    exact sub_self _
  have identity : n * (∑ i ∈ S, G.adj S U n i v * G.D (S.erase i) U v) =
      (∑ i ∈ S, (G.adj S U n i v)^2) +
      ((n-1) * G.D S U v) * (∑ i ∈ S, G.adj S U n i v) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [G.d_erase S U i hi]
    unfold adj
    ring
  rw [hzero,mul_zero,add_zero] at identity
  apply nonneg_of_mul_nonneg_right _ pos
  rw [identity]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma color_estimate (n : ℤ) (hn : n = (S.card : ℤ)) (hn2 : 2 ≤ n)
    (hM : G.mass S U ≤ n^2*(n+1)-2) (hr : G.residual S U n)
    (i : C) (hi : i ∈ S) :
    (2*n*(n+1)-1) * G.mass (S.erase i) U +
      2 * (∑ v ∈ U, G.adj S U n i v * G.D (S.erase i) U v) ≤
    n * (n+1)^2 * (G.mass (S.erase i) U - n*(n-1)^2) := by
  obtain ⟨I,hI,hw⟩ := G.independent_gain (S.erase i) U i (n+1)
  have a := sum_le_sum (G.arc_bound S U n hn hn2 hM hr i hi)
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,sum_add_distrib,
      G.sum_first _ _ (G.adj S U n i),G.sum_second _ _ (G.adj S U n i),← mul_sum] at a
  have lo := hr i hi I hI
  have b := mul_le_mul_of_nonneg_left hw (show 0 ≤ n by omega)
  have c := mul_le_mul_of_nonneg_left lo (show 0 ≤ n*(n+1)^2 from
    mul_nonneg (by omega) (sq_nonneg _))
  unfold mass at b c ⊢
  linarith only [a,b,c]

lemma scalar_impossible (n M : ℤ) (hn : 2 ≤ n) (hm : M ≤ n^2*(n+1)-2)
    (h : (2*n*(n+1)-1) * ((n-1)*M) ≤
      n*(n+1)^2*((n-1)*M - n*(n*(n-1)^2))) : False := by
  have np : 0 < n := by omega
  have p : 0 < n-1 := by omega
  have z : 0 ≤ n-2 := by omega
  have a := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (n-1)*(n*(n+1)*(n-1)+1) by positivity)
  have b : 0 < (n-1)*(n*(n+1)*(n-2)+2) := by positivity
  linarith only [h,a,b]

lemma residual_impossible (n : ℤ) (hn : n = (S.card : ℤ)) (hn2 : 2 ≤ n)
    (hM : G.mass S U ≤ n^2*(n+1)-2) (hr : G.residual S U n) : False := by
  have a := sum_le_sum (G.color_estimate S U n hn hn2 hM hr)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,
      G.erase_sum,sum_const,nsmul_eq_mul,← hn,sum_comm (s:=S) (t:=U)] at a
  have b : 0 ≤ ∑ v ∈ U, ∑ i ∈ S, G.adj S U n i v * G.D (S.erase i) U v :=
    sum_nonneg fun v _ => G.variance S U n hn (by omega) v
  apply scalar_impossible n (G.mass S U) hn2 hM
  linarith only [a,b]

theorem edge_bound :
    ¬ G.covers S U → (S.card : ℤ)^2 * ((S.card : ℤ)+1) ≤ G.mass S U := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    intro bad
    let n : ℤ := S.card
    have hn : n = (S.card : ℤ) := rfl
    have hn0 : 0 ≤ n := by rw [hn]; positivity
    change n^2*(n+1) ≤ G.mass S U
    have hnonneg : 0 ≤ G.mass S U := by unfold mass; positivity
    obtain ⟨M,hm⟩ := G.parity S U
    by_cases hn2 : 2 ≤ n
    · by_contra! small
      have even : ∃ t : ℤ, n^2*(n+1) = 2*t := by
        by_cases ev : n % 2 = 0
        · obtain ⟨k,hk⟩ : ∃ k : ℤ, n = 2*k := ⟨n/2,by omega⟩
          exact ⟨k*n*(n+1),by rw [hk]; ring⟩
        · obtain ⟨k,hk⟩ : ∃ k : ℤ, n+1 = 2*k := ⟨(n+1)/2,by omega⟩
          exact ⟨n^2*k,by rw [hk]; ring⟩
      obtain ⟨t,ht⟩ := even
      apply G.residual_impossible S U n hn hn2 (by omega)
      intro i hi I hi'
      have r : ¬G.covers (S.erase i) (U \ I) :=
        fun hr => bad (G.step S U hi hi' hr)
      have a := ih (S.erase i) (erase_ssubset hi) (U \ I) r
      have b : ((S.erase i).card : ℤ) = n-1 := by
        rw [card_erase_of_mem hi]
        omega
      rw [b] at a
      linarith
    · by_cases hz : n = 0
      · simpa [hz] using hnonneg
      have ho : n = 1 := by omega
      rw [ho]
      norm_num
      by_contra! small
      have eq : G.mass S U = 0 := by omega
      have ea : G.arcs S U = ∅ := card_eq_zero.mp (by unfold mass at eq; omega)
      have he : S.Nonempty := card_pos.mp (by omega)
      apply bad
      refine ⟨fun _ => U,?_,?_⟩
      · intro i hi u hu v hv h
        have : (i,u,v) ∈ G.arcs S U := (G.mem_arcs S U).mpr ⟨hi,hu,hv,h⟩
        simp [ea] at this
      · obtain ⟨i,hi⟩ := he
        exact fun v hv => ⟨i,hi,hv⟩

theorem cooperative (h : G.mass S U < (S.card : ℤ)^2 * ((S.card : ℤ)+1)) :
    G.covers S U := by
  by_contra bad
  exact (not_lt.mpr (G.edge_bound S U bad)) h

end
end CoverBound.System

#print axioms CoverBound.System.cooperative
