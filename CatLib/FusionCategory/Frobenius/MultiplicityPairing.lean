/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:56:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberPairing
public import CatLib.FusionCategory.IsotypicTracePairing
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # Multiplicity pairings on a connected étale fiber

The pairing used in Lemma 2.4 of Hexagon 2612.01644v2 pairs the
`U`-column with the `Uᘁ`-column by closing the product against the
unit projection. Its adjoint is the composite of duality, the Schur
pairing on `U`, and multiplication by a nonzero simple dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.MultiplicityPairing
open CategoryTheory MonoidalCategory MonObj FusionCenter Semisimple FrobeniusPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (U : C) {A : C} [MonObj A]

/-- The scalar of the product after insertion of the coevaluation of `U`. -/
def pairing (t : A ⟶ 𝟙_ C) : (U ⟶ A) →ₗ[k] ((Uᘁ : C) ⟶ A) →ₗ[k] k :=
  let scalar := (TensorCategory.unitEndEquiv C k).symm.toLinearMap.comp
    (End.linearEquiv (X := 𝟙_ C) (R := k)).symm.toLinearMap
  (tensorHomLinear₂ k U A (Uᘁ : C) A).compr₂
    (scalar.comp ((Linear.leftComp k _ (η_ U (Uᘁ))).comp
      (Linear.rightComp k _ (μ[A] ≫ t))))

theorem pairing_apply (t : A ⟶ 𝟙_ C) (f : U ⟶ A) (g : (Uᘁ : C) ⟶ A) :
    pairing k U t f g = (TensorCategory.unitEndEquiv C k).symm
      (End.of (η_ U (Uᘁ) ≫ (f ⊗ₘ g) ≫ μ[A] ≫ t)) := rfl

theorem pairing_smul_id (t : A ⟶ 𝟙_ C) (f : U ⟶ A) (g : (Uᘁ : C) ⟶ A) :
    pairing k U t f g • 𝟙 (𝟙_ C) = η_ U (Uᘁ) ≫ (f ⊗ₘ g) ≫ μ[A] ≫ t := by
  have h := (TensorCategory.unitEndEquiv C k).apply_symm_apply
    (End.of (η_ U (Uᘁ) ≫ (f ⊗ₘ g) ≫ μ[A] ≫ t))
  change algebraMap k (End (𝟙_ C)) (pairing k U t f g) = _ at h
  simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom h

/-- Transpose the second column through the cap of the algebra. -/
theorem pairing_trace (t : A ⟶ 𝟙_ C) (f : U ⟶ A) (g : (Uᘁ : C) ⟶ A) :
    pairing k U t f g = quantumDimension k (f ≫ toDual t ≫ gᘁ) := by
  rw [pairing_apply, quantumDimension]
  apply congrArg
  apply End.ext
  change η_ U (Uᘁ) ≫ (f ⊗ₘ g) ≫ μ[A] ≫ t =
    η_ U (Uᘁ) ≫ (f ≫ toDual t ≫ gᘁ) ▷ Uᘁ ≫ ε_ (Uᘁ : C) ((Uᘁ : C)ᘁ : C)
  rw [← toDual_evaluation, MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc (toDual t) g,
    comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation]

variable [IsAlgClosed k] [Simple U]

/-- The object-level transpose is invertible exactly where needed for
the second column. No choice of pivotal structure is required. -/
theorem perfect_of_iso (s : U ≅ (doubleDual C).obj U)
    (t : A ⟶ 𝟙_ C) [IsIso (toDual t)] : (pairing k U t).IsPerfPair := by
  let row : ((Uᘁ : C) ⟶ A) ≃ (A ⟶ U) :=
    ((rightAdjointMateEquiv (Uᘁ : C) A).trans
      (asIso (toDual t)).symm.homFromEquiv).trans s.symm.homToEquiv
  let scalar : Module.Dual k (U ⟶ A) ≃ₗ[k] Module.Dual k (U ⟶ A) :=
    .smulOfNeZero k _ (quantumDimension k s.hom) (simple_quantumDimension_ne_zero k s)
  let e := row.trans ((simplePairingEquiv k U A).trans scalar).toEquiv
  have eq : ⇑(pairing k U t).flip = ⇑e := by
    funext g
    apply LinearMap.ext
    intro f
    change pairing k U t f g = quantumDimension k s.hom * simplePairing k U A (row g) f
    rw [mul_comm, ← quantumTrace_comp_simple k s, pairing_trace]
    change _ = quantumDimension k ((f ≫ (toDual t ≫ rightAdjointMateEquiv _ _ g) ≫ s.inv) ≫ s.hom)
    rw [rightAdjointMateEquiv_apply, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact (LinearMap.IsPerfPair.of_bijective (pairing k U t).flip
    (by rw [eq]; exact e.bijective)).flip

/-- The perfect pairing on multiplicity spaces for a connected étale
fiber and any retraction of its unit. -/
theorem perfect [BraidedCategory C] (hA : IsConnectedEtaleAlgebraObject k A)
    (t : A ⟶ 𝟙_ C) (ht : η[A] ≫ t = 𝟙 _) : (pairing k U t).IsPerfPair := by
  let := FiberPairing.perfect k hA t ht
  exact perfect_of_iso k U (drinfeldIso U) t

end CatLib.Frobenius.MultiplicityPairing
