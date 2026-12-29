/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:58:01 +08:00
-/
module

public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.FusionCategory.ModularHeight.TwistInvolution
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Anisotropy from the squared twist

Without assuming pseudo-unitarity, connected étale algebras are supported on
simple classes with twist of order dividing two. If only the tensor unit
passes this test then every connected étale algebra is trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

namespace IsConnectedEtaleAlgebraObject

variable {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
include ha

/-- The involution on the algebra detects the square of the twist scalar
on every simple summand, irrespective of its multiplicity. -/
theorem twistScalar_sq_of_occurs (r : RibbonStructure C) (i : SimpleClass C)
    (hi : Module.finrank k (i.rep ⟶ A) ≠ 0) : twistScalar k r i ^ 2 = 1 := by
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hi)
  have h : f ≫ r.θ.hom.app A = r.θ.hom.app i.rep ≫ f := r.θ.hom.naturality f
  rw [← twistScalar_smul_id k r i, Linear.smul_comp] at h
  have t : f ≫ r.θ.hom.app A = twistScalar k r i • f := by simpa using h
  apply smul_left_injective k hf
  change twistScalar k r i ^ 2 • f = (1 : k) • f
  rw [sq, mul_smul, ← t, ← Linear.smul_comp, ← t, Category.assoc, ha.twist_square,
    Category.comp_id, one_smul]

/-- Connectedness fixes the vacuum multiplicity. If no other simple
can occur, the unit is an isomorphism of algebras. -/
theorem trivial_of_only_unit
    (only : ∀ i : SimpleClass C, Module.finrank k (i.rep ⟶ A) ≠ 0 → i = fusionUnitClass k) :
    Nonempty (Mon.trivial C ≅ Mon.mk A) := by
  by_contra ne
  have lo := two_le_fusionFPDim_of_nontrivial_algebra k A ha.not_isZero ne
  have dim : fusionFPDim k A = 1 := by
    let := SimpleClass.fintype k C
    let e := fusionUnitClassRepIso (C := C) k
    rw [fusionFPDim_sum_simples, Finset.sum_eq_single (fusionUnitClass k)]
    · rw [(Linear.homCongr k e (Iso.refl A)).finrank_eq, ha.2, fusionFPDim_iso k e,
        fusionFPDim_unit, Nat.cast_one, one_mul]
    · intro i _ hi
      rw [not_ne_iff.mp (mt (only i) hi), Nat.cast_zero, zero_mul]
    · simp
  linarith

end IsConnectedEtaleAlgebraObject

theorem completelyAnisotropic_of_twist_square (r : RibbonStructure C)
    (only : ∀ i : SimpleClass C, twistScalar k r i ^ 2 = 1 → i = fusionUnitClass k) :
    IsCompletelyAnisotropic k C :=
  fun _ _ ha => ha.trivial_of_only_unit fun i hi => only i (ha.twistScalar_sq_of_occurs r i hi)

/-- A common primitive order greater than two excludes every nonunit
simple, even if its quantum dimension is not positive. -/
theorem completelyAnisotropic_of_primitive_twists (r : RibbonStructure C)
    {n : ℕ} (gt : 2 < n)
    (p : ∀ i : SimpleClass C, i ≠ fusionUnitClass k → IsPrimitiveRoot (twistScalar k r i) n) :
    IsCompletelyAnisotropic k C := by
  apply completelyAnisotropic_of_twist_square r
  intro i sq
  by_contra ne
  exact gt.not_ge (Nat.le_of_dvd (by decide) ((p i ne).dvd_of_pow_eq_one 2 sq))

end CatLib
