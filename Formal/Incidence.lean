import Repetition

/-! The sharp bound on the number of relaxed variables. -/
open Finset
open scoped Classical
namespace CoverBound
noncomputable section
variable {H P : Type*}
variable (B : H → Finset P) (S : Finset H) (U : Finset P)

def active := U.filter (twice B S)
def freq (z : P) := (S.filter fun a => z ∈ B a).card
def exc := ∑ z ∈ U, (freq B S z - 1)
def integers := ∑ z ∈ U, (S.filter fun a => z ∉ B a).card

lemma freq_twice (z : P) : 1 < freq B S z ↔ twice B S z := by
  rw [freq,one_lt_card]
  simp only [mem_filter,twice]
  constructor
  · rintro ⟨a,⟨ha,za⟩,b,⟨hb,zb⟩,ab⟩
    exact ⟨a,ha,b,hb,ab,za,zb⟩
  · rintro ⟨a,ha,b,hb,ab,za,zb⟩
    exact ⟨a,⟨ha,za⟩,b,⟨hb,zb⟩,ab⟩

lemma exc_drop (a : H) :
    exc B S U ≤ exc B (S.erase a) U + (B a ∩ active B S U).card := by
  have mem : B a ∩ active B S U ⊆ U :=
    inter_subset_right.trans (filter_subset _ _)
  have size : (B a ∩ active B S U).card =
      ∑ z ∈ U, if z ∈ B a ∩ active B S U then (1:ℕ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter, inter_eq_right.mpr mem, Nat.cast_id]
  unfold exc
  rw [size,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  by_cases big : 1 < freq B S z
  · by_cases h : z ∈ B a
    · have both : z ∈ B a ∩ active B S U :=
        mem_inter.mpr ⟨h, mem_filter.mpr ⟨hz,(freq_twice B S z).mp big⟩⟩
      rw [if_pos both]
      have he : freq B S z ≤ freq B (S.erase a) z + 1 := by
        unfold freq
        rw [filter_erase]
        by_cases a' : a ∈ (S.filter fun x => z ∈ B x)
        · rw [card_erase_of_mem a']; omega
        · rw [erase_eq_of_notMem a']; omega
      omega
    have eq : freq B (S.erase a) z = freq B S z := by
      unfold freq
      rw [filter_erase,erase_eq_of_notMem]
      exact fun hm => h (mem_filter.mp hm).2
    rw [eq]
    omega
  · omega

def sparse (r : ℕ) : Prop :=
  ∀ T ⊆ S, (active B T U).card < T.card + r

lemma low (r : ℕ) (ns : S.Nonempty) (sp : sparse B S U r) :
    ∃ a ∈ S, (B a ∩ active B S U).card ≤ r+1 := by
  by_contra! all
  let R := active B S U
  have bound : R.card + 3 ≤ S.card + (r+2) := by
    have q := sp S (Subset.refl _)
    dsimp [R]; omega
  have cols : ∀ a ∈ S, (B a ∩ R) ⊆ R ∧ r+2 ≤ (B a ∩ R).card :=
    fun a ha => ⟨inter_subset_right,all a ha⟩
  obtain ⟨T,ht,_,L,hl,sz,rep⟩ := repeated (fun a => B a ∩ R) S R (r+2) ns cols bound
  have sub : L ⊆ active B T U := by
    intro z hz
    obtain ⟨a,ha,b,hb,ab,za,zb⟩ := rep z hz
    exact mem_filter.mpr ⟨(mem_filter.mp (hl hz)).1, a,ha,b,hb,ab,
      (mem_inter.mp za).1,(mem_inter.mp zb).1⟩
  have a := card_le_card sub
  have b := sp T ht
  omega

theorem excess_bound (r : ℕ) (sp : sparse B S U r) :
    exc B S U ≤ (r+1)*(S.card-1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 1
    · have q : exc B S U = 0 := by
        apply sum_eq_zero
        intro z _
        exact Nat.sub_eq_zero_of_le ((card_filter_le _ _).trans h)
      rw [q]
      exact Nat.zero_le _
    obtain ⟨a,ha,sm⟩ := low B S U r (card_pos.mp (by omega)) sp
    have q := ih (S.erase a) (erase_ssubset ha)
      (fun T ht => sp T (ht.trans (erase_subset _ _)))
    have q' := exc_drop B S U a
    have eq : S.card-1 = ((S.erase a).card-1) + 1 := by
      rw [card_erase_of_mem ha]
      omega
    rw [eq,Nat.mul_add,Nat.mul_one]
    omega

theorem integral_bound (r : ℕ) (sp : sparse B S U r)
    (ns : S.Nonempty) (size : U.card = S.card + r) :
    (S.card - 1)^2 ≤ integers B S U := by
  have h : U.card * S.card ≤ integers B S U + exc B S U + U.card := by
    have p : ∀ z ∈ U, S.card ≤ (S.filter (fun a => z ∉ B a)).card +
        (freq B S z - 1) + 1 := by
      intro z _
      have eq := card_filter_add_card_filter_not (s:=S) (fun a => z ∈ B a)
      unfold freq
      omega
    have q := sum_le_sum p
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,integers,exc] using q
  have a := excess_bound B S U r sp
  have d : S.card = S.card - 1 + 1 := by have := card_pos.mpr ns; omega
  have id : U.card*S.card = (S.card-1)^2 + (r+1)*(S.card-1) + U.card := by
    rw [size]
    conv_lhs => rw [d]
    conv_rhs => rhs; rw [d]
    ring
  omega

end
end CoverBound
