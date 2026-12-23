import Peeling

/-!
A repeated-symbol lemma. Members are indexed, so equal sets may occur
more than once. Sets are allowed to be larger than the stated lower bound.
-/
open Finset
open scoped Classical
namespace CoverBound
noncomputable section
variable {H P : Type*}
def twice (B : H → Finset P) (S : Finset H) (z : P) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ z ∈ B a ∧ z ∈ B b

def shares (B : H → Finset P) (S : Finset H) (U : Finset P) (k : ℕ) : Prop :=
  ∃ T ⊆ S, T.Nonempty ∧ ∃ R ⊆ U, T.card + k ≤ R.card + 2 ∧
    ∀ z ∈ R, twice B T z

lemma lift_shares (B : H → Finset P) {S : Finset H} {U : Finset P}
    {k : ℕ} {a b : H} {y : P} (hb : b ∈ S)
    (hab : a ≠ b) (hy : y ∈ U) (ya : y ∈ B a) (yb : y ∈ B b)
    (h : shares (fun x => if x = a then (B a ∪ B b).erase y else B x)
        (S.erase b) (U.erase y) k) : shares B S U k := by
  obtain ⟨T,ht,nt,R,hr,sz,rep⟩ := h
  have sn : T ⊆ S := ht.trans (erase_subset _ _)
  have rn : R ⊆ U := hr.trans (erase_subset _ _)
  have nb : b ∉ T := fun hx => notMem_erase _ _ (ht hx)
  have ny : y ∉ R := fun hx => notMem_erase _ _ (hr hx)
  by_cases at' : a ∈ T
  · refine ⟨insert b T,insert_subset_iff.mpr ⟨hb,sn⟩,insert_nonempty _ _,
        insert y R,insert_subset_iff.mpr ⟨hy,rn⟩,?_,?_⟩
    · rw [card_insert_of_notMem nb,card_insert_of_notMem ny]
      omega
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨a,mem_insert_of_mem at', b,mem_insert_self _ _,hab,ya,yb⟩
    obtain ⟨c,hc,d,hd,cd,zc,zd⟩ := rep z hz
    dsimp only at zc zd
    by_cases ca : c = a
    · subst c
      rw [if_pos rfl] at zc
      rw [if_neg (Ne.symm cd)] at zd
      rcases mem_union.mp (mem_erase.mp zc).2 with za|zb
      · exact ⟨a,mem_insert_of_mem hc,d,mem_insert_of_mem hd,cd,za,zd⟩
      · exact ⟨b,mem_insert_self _ _,d,mem_insert_of_mem hd,fun h => nb (h.symm ▸ hd),zb,zd⟩
    rw [if_neg ca] at zc
    by_cases da : d = a
    · subst d
      rw [if_pos rfl] at zd
      rcases mem_union.mp (mem_erase.mp zd).2 with za|zb
      · exact ⟨c,mem_insert_of_mem hc,a,mem_insert_of_mem hd,cd,zc,za⟩
      · exact ⟨c,mem_insert_of_mem hc,b,mem_insert_self _ _,fun h => nb (h ▸ hc),zc,zb⟩
    rw [if_neg da] at zd
    exact ⟨c,mem_insert_of_mem hc,d,mem_insert_of_mem hd,cd,zc,zd⟩
  · refine ⟨T,sn,nt,R,rn,sz,?_⟩
    intro z hz
    obtain ⟨c,hc,d,hd,cd,zc,zd⟩ := rep z hz
    dsimp only at zc zd
    rw [if_neg (show c ≠ a from fun h => at' (h ▸ hc))] at zc
    rw [if_neg (show d ≠ a from fun h => at' (h ▸ hd))] at zd
    exact ⟨c,hc,d,hd,cd,zc,zd⟩

theorem repeated (B : H → Finset P) (S : Finset H) (U : Finset P) (k : ℕ)
    (ns : S.Nonempty) (cols : ∀ a ∈ S, B a ⊆ U ∧ k ≤ (B a).card)
    (bound : U.card + 3 ≤ S.card + k) : shares B S U k := by
  classical
  induction S using Finset.strongInductionOn generalizing U B with
  | _ S ih =>
    obtain ⟨a,ha⟩ := ns
    have kn : k ≤ U.card := (cols a ha).2.trans (card_le_card (cols a ha).1)
    have many : 3 ≤ S.card := by omega
    have ne : ∀ x ∈ S, (S.erase x).Nonempty := by
      intro x hx
      rw [← card_pos, card_erase_of_mem hx]
      omega
    have up : ∀ (x : H) (_ : x ∈ S) (W : Finset P), W ⊆ U →
        shares B (S.erase x) W k → shares B S U k := by
      rintro x hx W sub ⟨T,ht,nt,R,hr,sz,rep⟩
      exact ⟨T,ht.trans (erase_subset _ _),nt,R,hr.trans sub,sz,rep⟩
    by_cases bnd : U.card + 3 < S.card + k
    · apply up a ha U (Subset.refl _)
      apply ih (S.erase a) (erase_ssubset ha) B U (ne a ha)
      · exact fun x hx => cols x (mem_erase.mp hx).2
      rw [card_erase_of_mem ha]
      omega
    by_cases all : ∀ y ∈ U, twice B (S.erase a) y
    · refine ⟨S.erase a,erase_subset _ _,ne a ha,U,Subset.refl _,?_,all⟩
      rw [card_erase_of_mem ha]
      omega
    push Not at all
    obtain ⟨y,hy,few⟩ := all
    have uy : 0 < U.card := card_pos.mpr ⟨y,hy⟩
    have shrink : ∀ x ∈ S, (∀ c ∈ S.erase x, y ∉ B c) → shares B S U k := by
      intro x hx unique
      apply up x hx (U.erase y) (erase_subset _ _)
      apply ih (S.erase x) (erase_ssubset hx) B (U.erase y) (ne x hx)
      · intro c hc
        have p := cols c (mem_erase.mp hc).2
        exact ⟨fun z hz => mem_erase.mpr ⟨fun e => unique c hc (e ▸ hz),p.1 hz⟩,p.2⟩
      rw [card_erase_of_mem hx, card_erase_of_mem hy]
      omega
    by_cases ex : ∃ b ∈ S.erase a, y ∈ B b
    case neg =>
      exact shrink a ha (fun c hc e => ex ⟨c,hc,e⟩)
    obtain ⟨b,hba,yb⟩ := ex
    obtain ⟨ba,hb⟩ := mem_erase.mp hba
    have lost : ∀ x ∈ S.erase b, x ≠ a → y ∉ B x := by
      intro x hx xa yx
      obtain ⟨xb,xs⟩ := mem_erase.mp hx
      exact few ⟨x,mem_erase.mpr ⟨xa,xs⟩,b,hba,xb,yx,yb⟩
    by_cases ya : y ∈ B a
    case neg =>
      apply shrink b hb
      intro x hx
      by_cases h : x = a
      · simpa [h] using ya
      exact lost x hx h
    by_cases big : k ≤ (B a ∩ B b).card
    · refine ⟨{a,b},insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩,
         insert_nonempty _ _, B a ∩ B b, (inter_subset_left).trans (cols a ha).1, ?_, ?_⟩
      · rw [card_pair ba.symm]
        omega
      intro z hz
      exact ⟨a,mem_insert_self _ _,b,mem_insert_of_mem (mem_singleton_self _),
        ba.symm,mem_inter.mp hz⟩
    apply lift_shares B hb ba.symm hy ya yb
    apply ih (S.erase b) (erase_ssubset hb) _ (U.erase y) (ne b hb)
    · intro c hc
      by_cases ca : c = a
      · rw [if_pos ca]
        refine ⟨erase_subset_erase y (union_subset (cols a ha).1 (cols b hb).1), ?_⟩
        rw [card_erase_of_mem (mem_union_left _ ya)]
        have := card_union_add_card_inter (B a) (B b)
        have pa := (cols a ha).2
        have pb := (cols b hb).2
        omega
      rw [if_neg ca]
      have p := cols c (mem_erase.mp hc).2
      exact ⟨fun z hz => mem_erase.mpr ⟨fun e => lost c hc ca (e ▸ hz),p.1 hz⟩,p.2⟩
    rw [card_erase_of_mem hb, card_erase_of_mem hy]
    omega

end
end CoverBound
