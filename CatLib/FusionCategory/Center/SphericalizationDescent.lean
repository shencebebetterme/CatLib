/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:46:21 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CanonicalFusion
public import CatLib.FusionCategory.Center.DimensionSquareEquivalence
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension

/-! # Descent of the intrinsic center square through sphericalization (EGNO 9.3.4) -/

@[expose] public section
noncomputable section
universe u
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory SphericalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] CategoricalGroupAction.trivial centerRigid FusionCategory.center
    CanonicalCover.fusion CanonicalCover.tensorAction

/-- The equivariant category for the canonical order-two action in the field universe. -/
abbrev CanonicalCover.Equivariantization (_k : Type u) (C : Type*) [Category* C] :=
  EquivariantObject CoverGroup.{u} C

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]
local notation "D" => CanonicalCover.Cover k C
local notation "E" => CanonicalCover.Equivariantization k C

/-- The equivariantization presenting sphericalization satisfies the center square
because it is tensor equivalent to the canonical pivotal cover. -/
theorem sphericalization_center_square
    (s : ∀ i : SimpleClass E, i.rep ≅ (doubleDual E).obj i.rep)
    (t : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 := by
  let e := CanonicalCover.equivariantizationEquivalence k C
  let : e.functor.Monoidal := CanonicalCover.equivariantizationMonoidal k C
  let : e.functor.Linear k := CanonicalCover.equivariantizationLinear k C
  exact center_dimension_square_of_pivotal_equivalence (A := D) (B := E) k e
    (CanonicalCover.pivotal (C := C) k) s t

/-- The order-two case of the equivariantized center formula descends the
pivotal center square to an arbitrary fusion category. -/
theorem center_square_of_sphericalization
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep)
    (eq : ∀ b : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual _).obj i.rep,
      categoricalDimOfIso k b = (Fintype.card CoverGroup.{u} : k)^2 * categoricalDimOfIso k t) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 := by
  let := SimpleClass.fintype k E
  let := SimpleClass.fintype k (Center E)
  let a := simpleDoubleDualIso (C := E) k
  let b := simpleDoubleDualIso (C := Center E) k
  have h := sphericalization_center_square k (C := C) a b
  rw [eq b, EquivariantObject.globalCategoricalDim k CoverGroup.{u} C s a, mul_pow] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) h

end CatLib.FusionCenter
