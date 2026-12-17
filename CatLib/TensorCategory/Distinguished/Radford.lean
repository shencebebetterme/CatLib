/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:43:10 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordTensor
public import CatLib.TensorCategory.Distinguished.RadfordPower
public import CatLib.TensorCategory.Distinguished.RadfordConjugation

/-! # Radford's formula in a finite tensor category

In Chapter 6, `D` is the distinguished object `Xρ`. EGNO writes `D` in
(7.64) for its dual. Thus the outer factors in that equation are `Dᘁ`
and `D` here. The proof compares the two transpositions on projectives
and uses their naturality to extend the comparison to all objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FiniteTensorCategory k C] {D : C} (hD : IsDistinguishedObject D)

/-- The comparison before cancelling the distinguished object. -/
def twisted : Crossing (leftTensorator C) (rightTensorator C) D :=
  let t := pairing k hD
  ⟨t.component, t.component_natural, t.component_tensor⟩

/-- EGNO Theorem 7.19.1, in the orientation of equation (7.64). -/
def isomorphism : doubleDual C ≅ doubleLeftDual C ⋙ tensorLeft (Dᘁ : C) ⋙ tensorRight D :=
  (twisted k hD).conjugationIso (hD.isTensorInvertible k)

/-- The comparison in (7.64) commutes with tensor products. -/
theorem isomorphism_tensor (X Y : C) :
    (doubleDualTensor X Y).hom ≫ (isomorphism k hD).hom.app (X ⊗ Y) =
      ((isomorphism k hD).hom.app X ⊗ₘ (isomorphism k hD).hom.app Y) ≫
        (conjugationTensor (leftTensorator C) (hD.isTensorInvertible k) X Y).hom :=
  (twisted k hD).conjugationIso_tensor (hD.isTensorInvertible k) X Y

include k in
/-- EGNO Corollary 7.19.2. The same positive power works on both sides. -/
theorem exists_power_iso (C : Type*) [Category* C] [FiniteTensorCategory k C] :
    ∃ n : ℕ, 0 < n ∧ ∃ i : power (doubleLeftDual C) n ≅ power (doubleDual C) n, ∀ X Y,
      (powerTensor (leftTensorator C) n X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor (rightTensorator C) n X Y).hom := by
  let := RingCategory.simpleUnit (C := C) k
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  obtain ⟨D, h⟩ := exists_distinguishedObject k C
  let t := pairing k h
  exact exists_doubleDual_power_iso (h.isTensorInvertible k) t.component t.component_natural
    t.component_tensor

/-- Specializing the distinguished object to the unit removes conjugation. -/
def unimodularIso (h : IsUnimodularCategory C) : doubleLeftDual C ≅ doubleDual C :=
  (twisted k (D := 𝟙_ C) h).toIso

theorem unimodularIso_tensor (h : IsUnimodularCategory C) (X Y : C) :
    (doubleLeftDualTensor X Y).hom ≫ (unimodularIso k h).hom.app (X ⊗ Y) =
      ((unimodularIso k h).hom.app X ⊗ₘ (unimodularIso k h).hom.app Y) ≫
        (doubleDualTensor X Y).hom :=
  (twisted k (D := 𝟙_ C) h).toIso_tensor X Y

end CatLib.Radford
