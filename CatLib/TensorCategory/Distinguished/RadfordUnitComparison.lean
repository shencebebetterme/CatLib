/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:51:51 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordUnitStructure
public import CatLib.TensorCategory.Distinguished.Radford
public import CatLib.CategoryTheory.Monoidal.Duality.PairingsCoherence

/-! # Unit compatibility in EGNO 7.19.1–3

These comparisons use the usual double-dual tensorators and the middle
contraction for conjugation. Each is realized by a Mathlib monoidal
isomorphism. The displayed unit maps are intrinsic to those tensorators.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
namespace CatLib.Radford

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [MonoidalCategory C]
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

/-- Both left dualities take the tensor unit to an isomorphic object.
The normalized unit comparison itself is obtained from the tensorator. -/
def leftUnitWitness [LeftRigidCategory C] : 𝟙_ C ≅ (doubleLeftDual C).obj (𝟙_ C) := by
  let u := leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit
  let p : ExactPairing (𝟙_ C) (ᘁ(𝟙_ C) : C) := exactPairingCongrRight u
  exact leftDualIso p (LeftRigidCategory.leftDual (ᘁ(𝟙_ C) : C)).exact

/-- A conjugate of a functor fixing the unit fixes it as well, by evaluation. -/
def conjugationUnitWitness {F : C ⥤ C} {D : C} [HasRightDual D] (hD : IsTensorInvertible D)
    (w : 𝟙_ C ≅ F.obj (𝟙_ C)) :
    𝟙_ C ≅ (F ⋙ tensorLeft (Dᘁ : C) ⋙ tensorRight D).obj (𝟙_ C) := by
  let := (hD.pairing_isIso (Dᘁ : C)).1
  exact (asIso (ε_ D (Dᘁ))).symm ≪≫ whiskerRightIso
    ((ρ_ (Dᘁ : C)).symm ≪≫ whiskerLeftIso (Dᘁ : C) w) D

/-- The canonical strong structure on the double right dual with its usual
binary comparison. -/
theorem rightCoherent [RightRigidCategory C] : Coherent (rightTensorator C) :=
  ⟨fun f g => FusionCenter.doubleDualTensor_natural f g, doubleDualTensor_associativity⟩

/-- The unit determined by the double right dual tensorator is the
usual comparison obtained by dualizing the tensor unit twice. -/
theorem right_unit_eq [RightRigidCategory C] :
    tensorUnitIso (rightTensorator C) FusionCenter.doubleDualUnit = FusionCenter.doubleDualUnit := by
  apply tensorUnitIso_eq
  let I := 𝟙_ C
  let u : I ≅ (doubleDual C).obj I := FusionCenter.doubleDualUnit
  have eq : (ρ_ I).hom ≫ u.hom = (u.hom ⊗ₘ u.hom) ≫ (doubleDualTensor I I).hom ≫
      (doubleDual C).map (ρ_ I).hom := by
    simpa only [Iso.trans_hom, tensorIso_hom, Category.assoc] using
      FusionCenter.Pairings.lift_right_unitor u
  change (doubleDualTensor I I).hom ≫ (doubleDual C).map (ρ_ I).hom ≫ u.inv =
    (u.inv ⊗ₘ u.inv) ≫ (ρ_ I).hom
  apply (cancel_epi (u.hom ⊗ₘ u.hom)).mp
  rw [← Category.assoc (u.hom ⊗ₘ u.hom) (u.inv ⊗ₘ u.inv), tensorHom_comp_tensorHom,
    Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc (doubleDualTensor I I).hom, ← Category.assoc, ← eq,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {F G : C ⥤ C} {a : Tensorator F} {b : Tensorator G} {D : C}

/-- Realize the conjugation isomorphism as an actual strong monoidal
isomorphism with the displayed contraction tensorator. -/
def Crossing.conjugationMonoidal [HasRightDual D] (s : Crossing a b D) (hD : IsTensorInvertible D)
    (h : Coherent b) (w : 𝟙_ C ≅ G.obj (𝟙_ C)) :
    MonoidalComparison b (conjugationTensor a hD) (s.conjugationIso hD) :=
  .ofSource _ (s.conjugationIso_tensor hD) (h.monoidal w) (h.monoidal_μ w)

/-- Any isomorphism of powers preserving their iterated tensorators is
monoidal with those exact tensorators as soon as the target is coherent. -/
def powerComparison (h : Coherent b) (w : 𝟙_ C ≅ G.obj (𝟙_ C)) {n : ℕ}
    (i : power F n ≅ power G n)
    (hi : ∀ X Y, (powerTensor a n X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor b n X Y).hom) :
    MonoidalComparison (powerTensor a n) (powerTensor b n) i := by
  letI := h.monoidal w
  exact .ofTarget i hi (powerMonoidal G n) (powerMonoidal_μ b (h.monoidal_μ w) n)

section Finite

variable (k : Type*) [Field k] [IsAlgClosed k] {A : Type*} [Category* A]
  [FiniteTensorCategory k A] {T : A} (hT : IsDistinguishedObject T)

/-- The tensor isomorphism of (7.64) with Mathlib's monoidal functor laws. -/
def isomorphismMonoidal :
    MonoidalComparison (rightTensorator A) (conjugationTensor (leftTensorator A)
      (hT.isTensorInvertible k)) (isomorphism k hT) :=
  (twisted k hT).conjugationMonoidal (hT.isTensorInvertible k) rightCoherent FusionCenter.doubleDualUnit

/-- The unit diagram of (7.64) for the canonical units of the two tensorators. -/
theorem isomorphism_unit :
    (FusionCenter.doubleDualUnit (C := A)).hom ≫
      (isomorphism k hT).hom.app (𝟙_ A) =
      (tensorUnitIso (conjugationTensor (leftTensorator A) (hT.isTensorInvertible k))
        (conjugationUnitWitness (hT.isTensorInvertible k) leftUnitWitness)).hom := by
  rw [← right_unit_eq]
  exact (isomorphismMonoidal k hT).unit _ _

include k in
/-- EGNO 7.19.2 with actual strong monoidal structures on both powers and
the unit square for the same positive exponent and the same isomorphism. -/
theorem exists_power_monoidal (A : Type*) [Category* A] [FiniteTensorCategory k A] :
    ∃ n : ℕ, 0 < n ∧ ∃ i : power (doubleLeftDual A) n ≅ power (doubleDual A) n,
      Nonempty (MonoidalComparison (powerTensor (leftTensorator A) n)
        (powerTensor (rightTensorator A) n) i) ∧
      (powerUnit (leftTensorator A) leftUnitWitness n).hom ≫ i.hom.app (𝟙_ A) =
        (powerUnit (rightTensorator A) FusionCenter.doubleDualUnit n).hom := by
  obtain ⟨n, hn, i, hi⟩ := exists_power_iso k A
  let t := powerComparison rightCoherent FusionCenter.doubleDualUnit i hi
  exact ⟨n, hn, i, ⟨t⟩, t.unit _ _⟩

/-- For a unimodular finite tensor category the uniterated double-dual
comparison is also a Mathlib monoidal isomorphism. -/
def unimodularIsoMonoidal (hu : IsUnimodularCategory A) :
    MonoidalComparison (leftTensorator A) (rightTensorator A) (unimodularIso k hu) :=
  .ofTarget _ (unimodularIso_tensor k hu) (rightCoherent.monoidal FusionCenter.doubleDualUnit)
    (rightCoherent.monoidal_μ FusionCenter.doubleDualUnit)

end Finite
end CatLib.Radford
