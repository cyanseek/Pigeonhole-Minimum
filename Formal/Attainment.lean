import Filling

/-! A feasible point of the full-row model forces an overloaded set even
if all relaxed coordinates are free real variables. -/
open Finset
open scoped Classical
namespace CoverBound
noncomputable section
variable {H P : Type*}

def clique (H : Type*) (D : Finset P) : System H P where
  edge _ p q := p ∈ D ∧ q ∈ D ∧ p ≠ q
  symm := fun h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loop := fun h => h.2.2 rfl

lemma positive_pair (S : Finset H) (f : H → ℝ) (sum : 1 ≤ ∑ j ∈ S, f j)
    (small : ∀ j ∈ S, f j < 1) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 0 < f a ∧ 0 < f b := by
  have pos : ∃ a ∈ S, 0 < f a := by
    by_contra! neg
    linarith [sum_nonpos neg]
  obtain ⟨a,ha,pa⟩ := pos
  have other : ∃ b ∈ S.erase a, 0 < f b := by
    by_contra! neg
    linarith [sum_nonpos neg, sum_erase_add S f ha, small a ha]
  obtain ⟨b,hb,pb⟩ := other
  exact ⟨a,ha,b,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,pa,pb⟩

variable (S : Finset H) (U D : Finset P) (B L R : H → Finset P)

lemma sharp_unsat (ns : S.Nonempty) (sub : D ⊆ U) (r : ℕ) (size : D.card = S.card+r)
    (sp : sparse B S D r) : Unsat S U D (clique H D) B L R := by
  rintro ⟨x,demand,collision,discrete,_,_⟩
  let F := D.filter fun p => ∃ j ∈ S, 1 ≤ x p j
  let T := S.filter fun j => ∀ p ∈ D, x p j < 1
  have fs : F ⊆ D := filter_subset _ _
  have ts : T ⊆ S := filter_subset _ _
  have slots : F.card ≤ (S \ T).card := by
    have choose : ∀ p, ∃ j, p ∈ F → j ∈ S ∧ 1 ≤ x p j := by
      intro p
      by_cases h : p ∈ F
      · obtain ⟨j,hj,hx⟩ := (mem_filter.mp h).2
        exact ⟨j,fun _ => ⟨hj,hx⟩⟩
      obtain ⟨j,_⟩ := ns
      exact ⟨j,fun e => (h e).elim⟩
    let f := fun p => Classical.choose (choose p)
    have hf : ∀ p ∈ F, f p ∈ S ∧ 1 ≤ x p (f p) :=
      fun p => Classical.choose_spec (choose p)
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hj,hx⟩ := hf p hp
      exact mem_sdiff.mpr ⟨hj,fun e => (not_lt.mpr hx) ((mem_filter.mp e).2 p (fs hp))⟩
    · intro p hp q hq eq
      obtain ⟨hj,hx⟩ := hf p hp
      have hy := (hf q hq).2
      by_contra ne
      have c := collision (f p) hj p (sub (fs hp)) q (sub (fs hq)) ⟨fs hp,fs hq,ne⟩
      change f p = f q at eq
      rw [← eq] at hy
      linarith
  have rem : D \ F ⊆ active B T D := by
    intro p hp
    obtain ⟨pd,np⟩ := mem_sdiff.mp hp
    have small : ∀ j ∈ S, x p j < 1 := by
      intro j hj
      exact lt_of_not_ge fun h => np (mem_filter.mpr ⟨pd,j,hj,h⟩)
    have rel : ∀ j ∈ S, 0 < x p j → j ∈ T ∧ p ∈ B j := by
      intro j hj xp
      have op := small j hj
      constructor
      · apply mem_filter.mpr
        refine ⟨hj,?_⟩
        intro q qd
        by_cases h : p = q
        · exact h ▸ op
        have c := collision j hj p (sub pd) q (sub qd) ⟨pd,qd,h⟩
        linarith
      · by_contra n
        rcases discrete p (sub pd) j hj n with a|a <;> linarith
    obtain ⟨a,ha,b,hb,ne,xp,yp⟩ := positive_pair S (x p) (demand p pd) small
    obtain ⟨ta,ba⟩ := rel a ha xp
    obtain ⟨tb,bb⟩ := rel b hb yp
    exact mem_filter.mpr ⟨pd,a,ta,b,tb,ne,ba,bb⟩
  have left := card_le_card rem
  rw [card_sdiff_of_subset fs] at left
  rw [card_sdiff_of_subset ts] at slots
  have n := sp T ts
  have t := card_le_card ts
  omega

theorem full_criterion (ns : S.Nonempty) (r : ℕ) (size : U.card = S.card+r) :
    Unsat S U U (clique H U) B L R ↔ sparse B S U r :=
  ⟨unsat_sparse S U U _ B L R r size ns (Subset.refl _),
   sharp_unsat S U U B L R ns (Subset.refl _) r size⟩

lemma clique_mass (sub : D ⊆ U) :
    (clique H D).mass S U = (S.card : ℤ) * D.card * ((D.card-1 : ℕ) : ℤ) := by
  have point : ∀ j : H, ∀ p : P, (clique H D).d U j p =
      if p ∈ D then ((D.card-1 : ℕ) : ℤ) else 0 := by
    intro j p
    by_cases h : p ∈ D
    · have a : (clique H D).near U j p = D.erase p := by
        ext q
        rw [System.near,mem_filter,mem_erase]
        simp only [clique]
        exact ⟨fun ⟨_,_,qd,pq⟩ => ⟨pq.symm,qd⟩,fun ⟨qp,qd⟩ => ⟨sub qd,h,qd,qp.symm⟩⟩
      rw [System.d,a,card_erase_of_mem h,if_pos h]
    · simp [System.d,System.near,clique,h]
  rw [System.mass_rows]
  unfold System.D
  rw [sum_comm]
  have q : ∀ j : H, ∑ p ∈ U, (clique H D).d U j p =
      (D.card : ℤ) * ((D.card-1 : ℕ) : ℤ) := by
    intro j
    simp only [point,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
               sum_const,nsmul_eq_mul]
  simp only [q,sum_const,nsmul_eq_mul,mul_assoc]

def relax_square (h : H) (A : Finset P) (j : H) :=
  if j = h then U else U \ A

lemma square_sparse (h : H) (A : Finset P) 
    (diff : (D \ A).card = 2) : sparse (relax_square U h A) S D 1 := by
  intro T _
  let Y := active (relax_square U h A) T D
  by_cases ne : Y.Nonempty
  · have inc : Y ⊆ D \ A := by
      intro p hp
      obtain ⟨pd,a,_,b,_,ab,pa,pb⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨pd,?_⟩
      by_cases ah : a = h
      · have bh : b ≠ h := fun e => ab (ah.trans e.symm)
        rw [relax_square,if_neg bh] at pb
        exact (mem_sdiff.mp pb).2
      rw [relax_square,if_neg ah] at pa
      exact (mem_sdiff.mp pa).2
    obtain ⟨p,hp⟩ := ne
    obtain ⟨a,ha,b,hb,ab,_,_⟩ := (mem_filter.mp hp).2
    have gt : 1 < T.card := one_lt_card.mpr ⟨a,ha,b,hb,ab⟩
    have le := card_le_card inc
    change Y.card < T.card + 1
    omega
  · change Y.card < T.card + 1
    simp [not_nonempty_iff_eq_empty.mp ne]

lemma square_count (h : H) (hs : h ∈ S) (A : Finset P) (au : A ⊆ U) :
    integers (relax_square U h A) S U = A.card * (S.card-1) := by
  have row : ∀ p ∈ U, (S.filter (fun j => p ∉ relax_square U h A j)).card =
      if p ∈ A then S.card-1 else 0 := by
    intro p pu
    by_cases pa : p ∈ A
    · have a : S.filter (fun j => p ∉ relax_square U h A j) = S.erase h := by
        ext j
        rw [mem_filter,mem_erase]
        by_cases eq : j = h <;> simp [relax_square,eq,pa,pu]
      rw [a,card_erase_of_mem hs,if_pos pa]
    · simp [relax_square,pa,pu,apply_ite (fun t => p ∈ t)]
  unfold integers
  rw [sum_congr rfl row,← sum_filter,filter_mem_eq_inter, inter_eq_right.mpr au,
      sum_const,nsmul_eq_mul,Nat.cast_id]

end
end CoverBound
