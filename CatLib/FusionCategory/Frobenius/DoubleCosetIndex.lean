/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:04:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndexClosure
public import CatLib.FusionCategory.Frobenius.LocalOrbitMass
public import CatLib.FusionCategory.Frobenius.IndexRealization
public import CatLib.TensorCategory.Crossed.Support

/-! # Double cosets and sums of component masses (Corollary 10.6)

We use retracts in the ambient semisimple category to express occurrence as
a constituent. Duality exchanges the two subcategories without a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped Classical CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C)

local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

/-- The simple constituents of the products U X V, with U in D and V in E. -/
def doubleCoset (X : C) : Finset I :=
  Finset.univ.filter fun i => ∃ U V : C, D.property U ∧ E.property V ∧
    Nonempty (Retract i.rep ((U ⊗ X) ⊗ V))

theorem mem_doubleCoset {X : C} {i : I} :
    i ∈ doubleCoset D E X ↔ ∃ U V : C, D.property U ∧ E.property V ∧
        Nonempty (Retract i.rep ((U ⊗ X) ⊗ V)) := by
  simp [doubleCoset]

theorem doubleCoset_nonempty (X : C) [Simple X] : (doubleCoset D E X).Nonempty :=
  ⟨SimpleClass.of X, (mem_doubleCoset D E).mpr ⟨𝟙_ C, 𝟙_ C,
    ObjectProperty.prop_unit _, ObjectProperty.prop_unit _,
    ⟨.ofIso (SimpleClass.repOfIso X ≪≫ (λ_ X).symm ≪≫ (ρ_ _).symm)⟩⟩⟩

theorem doubleCoset_stable (X : C) :
    let := RestrictAction.action D.property.ι C
    IsActionStableSet D.Category (doubleCoset D E X : Set I) := by
  intro act i j hi h
  let := regularLinearModuleCategory (C := C) ℂ
  let := restriction_linear (M := C) D
  obtain ⟨U, V, hu, hv, ⟨p⟩⟩ := (mem_doubleCoset D E).mp hi
  have ex : IsExactModuleAction D.Category C := fun _ _ _ => FusionCategory.projective ℂ _
  obtain ⟨L, f, ep⟩ := h.exists_translate_epi ℂ ex
  let := (ss _).isSplitEpi f
  let r : Retract j.rep (L.obj ⊗ i.rep) := ⟨section_ f, f, IsSplitEpi.id f⟩
  let e : L.obj ⊗ ((U ⊗ X) ⊗ V) ≅ ((L.obj ⊗ U) ⊗ X) ⊗ V :=
    (α_ L.obj (U ⊗ X) V).symm ≪≫ whiskerRightIso (α_ L.obj U X).symm V
  exact (mem_doubleCoset D E).mpr ⟨_, _, ObjectProperty.prop_tensor L.property hu, hv,
    ⟨(r.trans (p.map (tensorLeft L.obj))).trans (.ofIso e)⟩⟩

theorem doubleCoset_dual {X : C} {i : I} (h : i ∈ doubleCoset D E X) :
    fusionDualClass ℂ i ∈ doubleCoset E D (Xᘁ : C) := by
  obtain ⟨U, V, hu, hv, ⟨p⟩⟩ := (mem_doubleCoset D E).mp h
  let := simple_rightDual ℂ i.rep
  let r : Retract (i.repᘁ : C) (((U ⊗ X) ⊗ V)ᘁ : C) :=
    ⟨p.rᘁ, p.iᘁ, by rw [← comp_rightAdjointMate, p.retract, rightAdjointMate_id]⟩
  let e := rightDualTensorIso (U ⊗ X) V ≪≫
    whiskerLeftIso (Vᘁ : C) (rightDualTensorIso U X) ≪≫ (α_ _ _ _).symm
  exact (mem_doubleCoset E D).mpr ⟨_, _, E.rightDual_mem hv, D.rightDual_mem hu,
    ⟨((Retract.ofIso (SimpleClass.repOfIso (i.repᘁ : C))).trans r).trans (.ofIso e)⟩⟩

theorem doubleCoset_dual_iff {X : C} {i : I} :
    fusionDualClass ℂ i ∈ doubleCoset E D (Xᘁ : C) ↔ i ∈ doubleCoset D E X := by
  refine ⟨fun h => ?_, doubleCoset_dual D E⟩
  have k := doubleCoset_dual E D h
  rw [fusionDualClass_involutive] at k
  obtain ⟨U, V, hu, hv, ⟨p⟩⟩ := (mem_doubleCoset D E).mp k
  let e := (semisimple_iso_doubleDual ℂ ss X).some
  exact (mem_doubleCoset D E).mpr ⟨_, _, hu, hv,
    ⟨p.trans (.ofIso (whiskerRightIso (whiskerLeftIso U e.symm) V))⟩⟩

def fpMass (s : Finset I) : ℝ := ∑ i ∈ s, fusionFPDim ℂ i.rep ^ 2

theorem doubleCoset_dual_mass (X : C) :
    fpMass (doubleCoset D E X) = fpMass (doubleCoset E D (Xᘁ : C)) := by
  unfold fpMass
  exact Finset.sum_equiv (fusionDualClass_involutive (C := C) ℂ).toPerm
    (fun _ => (doubleCoset_dual_iff D E).symm) fun i _ => by
      change _ = fusionFPDim ℂ (fusionDualClass ℂ i).rep ^ 2
      exact congrArg (· ^ 2) (fpDim_dualClass ℂ i).symm

/-- The simple objects of the component of the restricted regular action. -/
def component (X : C) [Simple X] : Finset I := by
  let := RestrictAction.action D.property.ι C
  exact Finset.univ.filter fun i : I => orbit D.Category X i.rep

/-- Partition any stable set by the distinct orbits it meets. -/
theorem stable_partition {R : Type*} [AddCommMonoid R] (f : I → R) {s : Finset I} (hs : s.Nonempty)
    (stableSet : let := RestrictAction.action D.property.ι C
                 IsActionStableSet D.Category (s : Set I)) :
    ∃ (t : Finset (Finset I)) (J : Finset I → I), t.Nonempty ∧
      (∑ i ∈ s, f i) = ∑ a ∈ t, ∑ i ∈ component D (J a).rep, f i := by
  let := RestrictAction.action D.property.ι C
  let := regularLinearModuleCategory (C := C) ℂ
  let := restriction_linear (M := C) D
  let R := ActionReachable (M := C) D.Category
  let o (i : I) := Finset.univ.filter (R i)
  let t := s.image o
  have ex : IsExactModuleAction D.Category C := fun _ _ _ => FusionCategory.projective ℂ _
  have eq (i j : I) : o i = o j ↔ R j i := by
    constructor
    · intro h
      have a : i ∈ o i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ActionReachable.refl _⟩
      rw [h] at a
      exact (Finset.mem_filter.mp a).2
    intro h
    ext k
    simp only [o, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ik => h.trans ik, fun jk => (h.symm ℂ ex).trans jk⟩
  have pick (a : Finset I) : ∃ i ∈ s, a ∈ t → o i = a := by
    by_cases h : a ∈ t
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
      exact ⟨i, hi, fun _ => e⟩
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, fun x => (h x).elim⟩
  choose J mem hit using pick
  refine ⟨t, J, hs.image o, ?_⟩
  have maps (i : I) (hi : i ∈ s) : o i ∈ t := Finset.mem_image_of_mem o hi
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun a ha => ?_
  let P := orbit D.Category (J a).rep
  have fiber : s.filter (fun i => o i = a) = Finset.univ.filter (fun i : I => P i.rep) := by
    ext i
    have iff : P i.rep ↔ R (J a) i := by
      unfold P orbit
      rw [simpleSupportIn_rep_iff, SimpleClass.of_rep]
      rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff]
    rw [show o i = a ↔ R (J a) i from (congrArg (o i = ·) (hit a ha).symm).to_iff.trans (eq i _)]
    exact and_iff_right_of_imp (fun r => stableSet (mem a) r)
  exact congrArg (fun u => ∑ i ∈ u, f i) fiber

/-- Specialize the partition to the squared FP dimensions. -/
theorem stable_mass {s : Finset I} (hs : s.Nonempty)
    (stableSet : let := RestrictAction.action D.property.ι C
                 IsActionStableSet D.Category (s : Set I)) :
    let := regularLinearModuleCategory (C := C) ℂ
    ∃ (t : Finset (Finset I)) (J : Finset I → I), t.Nonempty ∧
      fpMass s / D.fpDim =
        ∑ a ∈ t, normalizedMass D ss (fusionFPDim ℂ) (J a).rep := by
  intro reg
  let := RestrictAction.action D.property.ι C
  let := restriction_linear (M := C) D
  obtain ⟨t,J,ht,eq⟩ := stable_partition D (fun i => fusionFPDim ℂ i.rep ^ 2) hs stableSet
  refine ⟨t,J,ht,?_⟩
  rw [fpMass,eq,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  let P := orbit D.Category (J a).rep
  obtain ⟨fin, _, underlying⟩ := orbitStructure D.Category ss (J a).rep
  let := SimpleClass.fintype ℂ P.FullSubcategory
  unfold component
  change _ = mass (fun K : P.FullSubcategory => fusionFPDim ℂ K.obj) / D.fpDim
  rw [sum_supported P underlying (fun e => fusionFPDim_iso ℂ e), Finset.sum_filter]

/-- Any nonempty union of right D-cosets has a normalized FP dimension
in the common set of cyclotomic indices of Corollary 12.2. -/
theorem stable_index {s : Finset I} (hs : s.Nonempty)
    (h : let := RestrictAction.action D.property.ι C
         IsActionStableSet D.Category (s : Set I)) :
    fpMass s / D.fpDim ∈ indexValues := by
  let := regularLinearModuleCategory (C := C) ℂ
  let : Nonempty I := ⟨fusionUnitClass ℂ⟩
  obtain ⟨t, J, ht, e⟩ := stable_mass D hs h
  rw [e]
  exact normalizedMass_sum_mem D (regular_vector C) (regular_ind C) ss
    (fusionGlobalFPDim_numbering ℂ (Equiv.refl I)).symm t ht (fun a => (J a).rep)

/-- Both double-coset normalizations belong to the very same set as
the connected Frobenius algebra indices. -/
theorem doubleCoset_indices (X : C) [Simple X] :
    fpMass (doubleCoset D E X) / D.fpDim ∈ indexValues ∧
    fpMass (doubleCoset D E X) / E.fpDim ∈ indexValues := by
  refine ⟨stable_index D (doubleCoset_nonempty D E X) (doubleCoset_stable D E X), ?_⟩
  let := simple_rightDual ℂ X
  rw [doubleCoset_dual_mass]
  exact stable_index E (doubleCoset_nonempty E D _) (doubleCoset_stable E D _)

/-- Corollary 10.6, FP integrality and (10.8) for either denominator. -/
theorem corollary10_6_fp (X : C) [Simple X] (H : ClosedSimpleClasses ℂ C)
    (h : H = D ∨ H = E) :
    let q := fpMass (doubleCoset D E X) / H.fpDim
    IsIntegral ℤ q ∧ (q < 4 → ∃ n : ℕ, 3 ≤ n ∧ q = 4 * Real.cos (Real.pi / n) ^ 2) := by
  have v : IndexSpectrum (fpMass (doubleCoset D E X) / H.fpDim) := by
    rcases h with rfl | rfl
    · exact (doubleCoset_indices H E X).1.1
    exact (doubleCoset_indices D H X).2.1
  exact ⟨v.integral, v.jones⟩

local notation "T" => (ClosedSimpleClasses.trivial (C := C) ℂ)

private theorem unit_factor {U Z : C} (hu : (T).property U) (F : C ⥤ C) [F.Additive]
    (h : 0 < Module.finrank ℂ (Z ⟶ F.obj U)) :
    0 < Module.finrank ℂ (Z ⟶ F.obj (𝟙_ C)) := by
  rw [hom_finrank_map_eq_sum_simples] at h
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  have e : i = fusionUnitClass ℂ :=
    hu i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right hi))
  subst i
  rw [← (Linear.homCongr ℂ (Iso.refl Z) (F.mapIso (fusionUnitClassRepIso ℂ))).finrank_eq]
  exact Nat.pos_of_mul_pos_left hi

theorem trivial_doubleCoset (X : C) [Simple X] :
    doubleCoset T T X = {SimpleClass.of X} := by
  have sub : doubleCoset T T X ⊆ {SimpleClass.of X} := by
    intro i hi
    obtain ⟨U, V, hu, hv, ⟨p⟩⟩ := (mem_doubleCoset T T).mp hi
    have nz : p.i ≠ 0 := fun e => id_nonzero i.rep (by simpa [e] using p.retract.symm)
    have r := unit_factor (Z := i.rep) hv (tensorLeft (U ⊗ X))
      (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨p.i, nz⟩)
    have l := unit_factor (Z := i.rep) hu (tensorRight X ⋙ tensorRight (𝟙_ C)) r
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp l
    let e : ((𝟙_ C ⊗ X) ⊗ 𝟙_ C) ≅ X := ρ_ _ ≪≫ λ_ X
    have ne : f ≫ e.hom ≠ 0 := fun z => hf ((cancel_mono e.hom).mp (by rw [z, zero_comp]))
    let := isIso_of_hom_simple ne
    exact Finset.mem_singleton.mpr ((SimpleClass.of_rep i).symm.trans
      (SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ e.hom)⟩))
  exact Finset.eq_singleton_iff_unique_mem.mpr (by
    obtain ⟨i, hi⟩ := doubleCoset_nonempty T T X
    exact ⟨Finset.mem_singleton.mp (sub hi) ▸ hi, fun j hj => Finset.mem_singleton.mp (sub hj)⟩)

/-- Sharpness of Corollary 10.6 over the trivial subcategories. -/
theorem corollary10_6_realization (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : FusionCategory ℂ A)
      (_ : Fintype (SimpleClass A)) (X : A), Simple X ∧
        let V := ClosedSimpleClasses.trivial (C := A) ℂ
        fpMass (doubleCoset V V X) / V.fpDim = 4 * Real.cos (Real.pi / n) ^ 2 := by
  obtain ⟨A, cat, fus, X, simple, h⟩ := verlindeFundamentals n hn
  let := SimpleClass.fintype ℂ A
  refine ⟨A, cat, fus, inferInstance, X, simple, ?_⟩
  dsimp only
  rw [trivial_doubleCoset, ClosedSimpleClasses.fpDim_trivial, div_one, fpMass,
    Finset.sum_singleton, fusionFPDim_iso ℂ (SimpleClass.repOfIso X), h]
  ring

end CatLib.Frobenius.Local
