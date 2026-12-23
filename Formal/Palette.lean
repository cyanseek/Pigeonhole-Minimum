import Peeling

/-! Symmetric conflicts, with ordered arcs used throughout the counts. -/
open Finset
open scoped Classical
namespace CoverBound
noncomputable section

variable {C V : Type*}

structure System (C V : Type*) where
  edge : C → V → V → Prop
  symm : ∀ {i u v}, edge i u v → edge i v u
  loop : ∀ {i u}, ¬ edge i u u

namespace System
variable (G : System C V) (S : Finset C) (U : Finset V)
abbrev Arc (C V : Type*) := C × V × V
def flip (e : Arc C V) : Arc C V := (e.1, e.2.2, e.2.1)
def arcs : Finset (Arc C V) := (S ×ˢ U ×ˢ U).filter fun e => G.edge e.1 e.2.1 e.2.2
def near (i : C) (u : V) := U.filter (G.edge i u)
def d (i : C) (u : V) : ℤ := (G.near U i u).card
def D (u : V) : ℤ := ∑ j ∈ S, G.d U j u
def mass : ℤ := (G.arcs S U).card
def independent (i : C) (I : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ G.edge i u v
def covers : Prop :=
  ∃ I : C → Finset V, (∀ i ∈ S, G.independent i (I i)) ∧
    ∀ u ∈ U, ∃ i ∈ S, u ∈ I i

@[simp] lemma mem_arcs {e : Arc C V} :
    e ∈ G.arcs S U ↔ e.1 ∈ S ∧ e.2.1 ∈ U ∧ e.2.2 ∈ U ∧ G.edge e.1 e.2.1 e.2.2 := by
  simp only [arcs, mem_filter, mem_product]
  tauto

lemma swap_mem {e : Arc C V} (h : e ∈ G.arcs S U) : flip e ∈ G.arcs S U := by
  obtain ⟨a,b,c,d⟩ := (G.mem_arcs S U).mp h
  exact (G.mem_arcs S U).mpr ⟨a,c,b,G.symm d⟩

lemma swap_sum (f : Arc C V → ℤ) :
    ∑ e ∈ G.arcs S U, f (flip e) = ∑ e ∈ G.arcs S U, f e := by
  exact sum_bij' (fun e _ => flip e) (fun e _ => flip e)
    (fun _ h => G.swap_mem S U h) (fun _ h => G.swap_mem S U h)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma sum_first (f : V → ℤ) :
    ∑ e ∈ G.arcs S U, f e.2.1 = ∑ u ∈ U, f u * G.D S U u := by
  simp only [arcs, sum_filter, sum_product, D, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

lemma sum_second (f : V → ℤ) :
    ∑ e ∈ G.arcs S U, f e.2.2 = ∑ u ∈ U, f u * G.D S U u := by
  exact (G.swap_sum S U (fun e => f e.2.1)).trans (G.sum_first S U f)

lemma mass_rows : G.mass S U = ∑ u ∈ U, G.D S U u := by
  simpa [mass] using G.sum_first S U (fun _ => 1)

lemma mass_cols : G.mass S U = ∑ i ∈ S, G.mass {i} U := by
  simp only [mass_rows,D,sum_singleton]
  exact sum_comm

lemma m_erase (i : C) (hi : i ∈ S) :
    G.mass (S.erase i) U = G.mass S U - G.mass {i} U := by
  rw [G.mass_cols (S.erase i) U,G.mass_cols S U,eq_sub_iff_add_eq]
  exact sum_erase_add _ _ hi

lemma d_erase (i : C) (hi : i ∈ S) (u : V) :
    G.D (S.erase i) U u = G.D S U u - G.d U i u := by
  rw [eq_sub_iff_add_eq]
  exact sum_erase_add _ _ hi

lemma erase_sum :
    ∑ i ∈ S, G.mass (S.erase i) U = ((S.card : ℤ) - 1)*G.mass S U := by
  rw [sum_congr rfl (fun i hi => G.m_erase S U i hi), sum_sub_distrib,
      ← mass_cols, sum_const, nsmul_eq_mul]
  ring

lemma arcs_sub {W : Finset V} (hw : W ⊆ U) : G.arcs S W ⊆ G.arcs S U := by
  intro e he
  obtain ⟨a,b,c,d⟩ := (G.mem_arcs S W).mp he
  exact (G.mem_arcs S U).mpr ⟨a,hw b,hw c,d⟩

lemma arcs_inner (I : Finset V) (hi : I ⊆ U) :
    (G.arcs S U).filter (fun e => e.2.1 ∈ I ∧ e.2.2 ∈ I) = G.arcs S I := by
  ext e
  simp only [mem_filter, mem_arcs]
  exact ⟨fun ⟨⟨a,_,_,d⟩,b,c⟩ => ⟨a,b,c,d⟩,
         fun ⟨a,b,c,d⟩ => ⟨⟨a,hi b,hi c,d⟩,b,c⟩⟩

lemma arcs_rest (I : Finset V) :
    (G.arcs S U).filter (fun e => e.2.1 ∉ I ∧ e.2.2 ∉ I) = G.arcs S (U \ I) := by
  ext e
  simp only [mem_filter,mem_arcs,mem_sdiff]
  tauto

lemma remove (I : Finset V) (hi : I ⊆ U) :
    G.mass S (U \ I) = G.mass S U - 2 * (∑ u ∈ I, G.D S U u) + G.mass S I := by
  let h (u : V) : ℤ := if u ∈ I then 1 else 0
  have one : ∑ e ∈ G.arcs S U, h e.2.1 = ∑ u ∈ I, G.D S U u := by
    rw [G.sum_first]
    have he : U.filter (fun u => u ∈ I) = I := by
      rw [filter_mem_eq_inter, inter_eq_right.mpr hi]
    simp only [h,ite_mul,zero_mul,one_mul,← sum_filter,he]
  have two : ∑ e ∈ G.arcs S U, h e.2.2 = ∑ u ∈ I, G.D S U u :=
    (G.swap_sum S U (fun e => h e.2.1)).trans one
  have q : ∑ e ∈ G.arcs S U, (if e.2.1 ∉ I ∧ e.2.2 ∉ I then (1:ℤ) else 0) =
      ∑ e ∈ G.arcs S U, (1 - h e.2.1 - h e.2.2 +
      (if e.2.1 ∈ I ∧ e.2.2 ∈ I then (1:ℤ) else 0)) := by
    apply sum_congr rfl
    intro e _
    by_cases a : e.2.1 ∈ I <;> by_cases b : e.2.2 ∈ I <;> simp [a,b,h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,one,two,sum_boole,sum_boole,
      G.arcs_rest S U I, G.arcs_inner S U I hi,sum_const,nsmul_eq_mul,mul_one] at q
  unfold mass
  linarith

lemma mass_one (u : V) : G.mass S {u} = 0 := by
  simp [mass_rows,D,d,near,filter_singleton,G.loop]

lemma parity : ∃ M : ℤ, G.mass S U = 2*M := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨x,hx⟩ := hu
      have ss : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr hx
      obtain ⟨y,hy⟩ := ih (U \ {x}) (sdiff_ssubset ss (singleton_nonempty _))
      have h := G.remove S U {x} ss
      rw [sum_singleton,mass_one] at h
      exact ⟨y + G.D S U x, by linarith⟩
    · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hu, mass_rows]⟩

lemma tiny (u v : V) (hne : u ≠ v) : G.mass S {u,v} ≤ 2 * (S.card : ℤ) := by
  have a : ∀ i, G.d {u,v} i u ≤ 1 := by
    intro i
    by_cases h : G.edge i u v <;> simp [d,near,filter_insert,filter_singleton,G.loop,h]
  have b : ∀ i, G.d {u,v} i v ≤ 1 := by
    intro i
    by_cases h : G.edge i v u <;> simp [d,near,filter_insert,filter_singleton,G.loop,h]
  rw [G.mass_cols, show 2 * (S.card : ℤ) = ∑ _i ∈ S,(2 : ℤ) by simp [mul_comm]]
  apply sum_le_sum
  intro i _
  rw [mass_rows,sum_insert (by simpa using hne),sum_singleton]
  simp only [D,sum_singleton]
  linarith [a i,b i]

lemma mass_indep {i : C} {I : Finset V} (hi : G.independent i I) :
    G.mass {i} I = 0 := by
  have a : G.arcs {i} I = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨a,b,c,d⟩ := (G.mem_arcs _ _).mp h
    exact hi b c (mem_singleton.mp a ▸ d)
  simp [mass,a]

lemma step {i : C} (hi : i ∈ S) {I : Finset V}
    (hind : G.independent i I) (hr : G.covers (S.erase i) (U \ I)) : G.covers S U := by
  obtain ⟨L,hl,hu⟩ := hr
  refine ⟨fun j => if j = i then I else L j, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · simpa [hji] using hind
    simpa [hji] using hl j (mem_erase.mpr ⟨hji,hj⟩)
  · intro u h
    by_cases hv : u ∈ I
    · exact ⟨i,hi, by simpa using hv⟩
    obtain ⟨j,hj,hk⟩ := hu u (mem_sdiff.mpr ⟨h,hv⟩)
    obtain ⟨hji,hj'⟩ := mem_erase.mp hj
    exact ⟨j,hj',by simpa [hji] using hk⟩

end System
end
end CoverBound
