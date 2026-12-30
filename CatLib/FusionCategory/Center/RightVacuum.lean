/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:15:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorRightComparison
public import CatLib.TensorCategory.Pivotal.VacuumCoefficient
public import CatLib.FusionCategory.Center.PivotalDimensionSquare

/-! # Reading the vacuum coefficient in the regular representation

For a simple self-dual generator the vacuum entry of the three-letter
change of basis is the reciprocal pairing trace. Its square is the
inverse squared norm. No sphericality assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorRightComparison
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    {Y : C} (s : Retract (𝟙_ C) (Y ⊗ Y)) {z : k}

local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight
local notation "u" => atom Y
local notation "v" => prod u u
local notation "S" => retract (unit C) v s

omit [IsAlgClosed k] in
theorem vacuum_entry
    (h : tensorRight Y ◁ₜ (S).i ≫ (S).r ▷ₜ tensorRight Y = z • 𝟙 (tensorRight Y)) :
    (ρ_ Y).inv ≫ Y ◁ s.i ≫ (α_ Y Y Y).inv ≫ s.r ▷ Y ≫ (λ_ Y).hom = z • 𝟙 Y := by
  apply TensorRightComparison.injective u u
  rw [← compose _ (prod u (unit C)), ← compose _ (prod u v), ← compose _ (prod v u),
    ← compose _ (prod (unit C) u),right_unit_inv,← left,association_inv,← right,
    left_unit,smul,identity]
  simp only [Category.id_comp,Category.comp_id]
  exact h

theorem square_loop [Simple Y] (q : ExactPairing Y Y)
    (h : tensorRight Y ◁ₜ (S).i ≫ (S).r ▷ₜ tensorRight Y = z • 𝟙 (tensorRight Y))
    (p : PivotalStructure C) : (z * pivotalDimension k p Y)^2 = 1 := by
  have eq := pairingTrace_mul_vacuum q s (vacuum_entry s h)
  have norm := pairingNorm_eq k q q (p.iso.app Y)
  have dim : pivotalDimension k p Y = pivotalDimension k p (Yᘁ : C) :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (pivotalDimension_iso p (rightDualIso q (HasRightDual.exact (X := Y))))
  rw [pairingNorm,squaredNorm_pivotal,← dim] at norm
  rw [mul_comm,mul_pow,sq (pivotalDimension k p Y),← norm,← sq,← mul_pow,eq,one_pow]

end CatLib.TensorRightComparison
