/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:54:45 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Braiding
public import CatLib.FusionCategory.Grading.MonodromyGrading

/-! # The symmetric complement of a braided near-integral category

The monodromy scalar of an ordinary simple against the exceptional generator
squares to one on the unit summand. Thus the ordinary simples centralize
each other, and a nontrivial sign forces the exceptional multiplicity to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "L" => SimpleClass C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
local notation "d" => (fun i : L => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))
include h

theorem monodromy (r : RibbonStructure C) {i : L} (hi : i ≠ ρ) :
    ScalarMonodromy (Vafa.twistUnit ℂ r i)⁻¹ i.rep ρ.rep := by
  change (doubleBraiding _ _).hom = (twistScalar ℂ r i)⁻¹ • 𝟙 _
  have nz : twistScalar ℂ r i ≠ 0 := (Vafa.twistUnit ℂ r i).ne_zero
  rw [← h.twist_smul_monodromy r hi, inv_smul_smul₀ nz]

omit h [Fintype L] in
private theorem restrict_square {i j : L} {a : ℂˣ}
    (m : ScalarMonodromy a i.rep ρ.rep)
    (nz : fusionMultiplicity ℂ ρ.rep ρ.rep j.rep ≠ 0) :
    ScalarMonodromy (a * a) i.rep j.rep := by
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
  let := mono_of_nonzero_from_simple hf
  let := (tensorLeftAdjunction i.rep (i.repᘁ : C)).isRightAdjoint
  let : Mono (i.rep ◁ f) := (tensorLeft i.rep).map_mono f
  exact (m.tensor_right m).of_mono_right f

theorem square_nonzero {j : L} (hj : j ≠ ρ) :
    fusionMultiplicity ℂ ρ.rep ρ.rep j.rep ≠ 0 := by
  intro z
  exact (fusionFPDim_rep_pos ℂ j).ne' (by rw [← h.square_multiplicity hj, z, Nat.cast_zero])

theorem monodromy_sign {i : L} {a : ℂˣ} (m : ScalarMonodromy a i.rep ρ.rep) :
    a * a = 1 := by
  have nu : fusionUnitClass ℂ ≠ ρ := by
    obtain ⟨S,e⟩ := h
    exact (e _).mp S.unit
  have u := restrict_square m (h.square_nonzero nu)
  let f := (fusionUnitClassRepIso (C := C) ℂ).hom
  let : IsIso (i.rep ◁ f) := inferInstanceAs (IsIso ((tensorLeft i.rep).map f))
  exact u.unique (Simple.not_isZero _) ((ScalarMonodromy.unit_right i.rep).of_mono_right f)

theorem twist_sq (r : RibbonStructure C) {i : L} (hi : i ≠ ρ) :
    twistScalar ℂ r i ^ 2 = 1 := by
  have e := h.monodromy_sign (h.monodromy r hi)
  rw [← mul_inv_rev, inv_eq_one] at e
  exact (sq _).trans (congrArg Units.val e)

theorem complement_centralizes {i j : L} (hi : i ≠ ρ) (hj : j ≠ ρ) :
    Centralizes i.rep j.rep := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  have m := h.monodromy (ribbonOfSphericalPivot ℂ p hs) hi
  have e := restrict_square m (h.square_nonzero hj)
  rw [h.monodromy_sign m] at e
  exact ScalarMonodromy.one_iff.mp e

theorem symmetric_complement (S : ClosedSimpleClasses ℂ C) (mem : ∀ i, S.mem i ↔ i ≠ ρ) :
    S ≤ S.centralizer := by
  intro i hi Y hY
  apply Centralizes.symm
  suffices braidedCentralizer (fun X => X = i.rep) Y from this i.rep rfl
  rw [← centralizerClasses_property ℂ]
  intro j hj X hX
  subst X
  exact h.complement_centralizes ((mem _).mp (hY j hj)) ((mem _).mp hi)

theorem kappa_eq_zero {i : L} (hi : i ≠ ρ) (nt : ¬ (Z).mem i) :
    fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep = 0 := by
  by_contra nz
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  have m := h.monodromy (ribbonOfSphericalPivot ℂ p hs) hi
  have e := restrict_square m nz
  rw [h.monodromy_sign m] at e
  exact nt ((h.transparent_iff _).mpr (ScalarMonodromy.one_iff.mp e))

theorem complement_tannakian_iff (S : ClosedSimpleClasses ℂ C)
    (mem : ∀ i, S.mem i ↔ i ≠ ρ) :
    letI := S.fusionCategory
    letI := inheritedSymmetry S (h.symmetric_complement S mem)
    IsTannakian ℂ S.Category ↔ S ≤ (Z) := by
  let := S.fusionCategory
  let := inheritedSymmetry S (h.symmetric_complement S mem)
  refine ⟨fun tan => ?_, fun le => h.tannakian_of_central S (h.symmetric_complement S mem) le (fun e => (mem ρ).mp e rfl)⟩
  let := SymmetricFusionCategory.ofExisting ℂ S.Category
  intro i hi
  apply h.tannakian_le_center S.property.ι S.property.fullyFaithfulι tan
  exact ⟨⟨i.rep, (S.simple_rep i).mpr hi⟩, ⟨Iso.refl _⟩⟩

end CatLib.IsNearIntegralAt
