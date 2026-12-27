/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:17:01 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleModularity
public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.Modular.BranchingOver

/-! # Branching for local modules

The unit row and the transpose of the forgetful matrix come from the
free–forgetful adjunction. For modular ribbons the unnormalized S-matrix
identity then suffices for the global dimension and all four normalized
branching identities of Kirillov–Ostrik, Theorem 4.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Matrix
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (A : C) [MonObj A]

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)

/-- Restriction to the ambient category, in the bases of simple classes. -/
def branchMatrixOver : Matrix I J k :=
  Matrix.of fun i j => (Module.finrank k (i.rep ⟶ j.rep.obj.A) : k)

local notation "B" => branchMatrixOver k A

/-- The transpose records the local part of free induction. -/
theorem branch_induction (i : I) (j : J) :
    (B)ᵀ j i = (Module.finrank k ((rightModuleMonad A).free.obj i.rep ⟶ j.rep.obj) : k) :=
  congrArg (Nat.cast : ℕ → k)
    (adjointHomLinearEquiv k (RightModules.freeAdjunction A) i.rep j.rep.obj).finrank_eq

variable [IsAlgClosed k] (h : IsConnectedEtaleAlgebraObject k A)

/-- Only the local tensor unit restricts with a copy of the ambient unit. -/
theorem branch_unit_over [DecidableEq J] (j : J) :
    letI := braidedFusion k A h
    (B) (fusionUnitClass k) j = if fusionUnitClass k = j then 1 else 0 := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  have e := (Linear.homCongr k (fusionUnitClassRepIso k (C := C)) (Iso.refl j.rep.obj.A)).finrank_eq
  have f := (Linear.homCongr k (fusionUnitClassRepIso k (C := LocalModules A)) (Iso.refl j.rep)).finrank_eq
  dsimp only [branchMatrixOver, Matrix.of_apply]
  rw [e, ← (unitHomLinearEquiv k A j.rep).finrank_eq, ← f, simpleClass_hom_finrank]
  simp

variable (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalModules A))]

local notation "a" => pivotalDimension k r.toBraidingTwist.toPivotal A
local notation "l" => ribbon k A h r ht

/-- The global dimension formula follows by evaluating the square of the
branching equation on the two units. -/
theorem premodularDim_of_sMatrix_restriction (hr : r.IsModular k) :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    (l).IsModular k → r.sMatrix k * B = (a) • (B * (l).sMatrix k) →
    TensorCategory.premodularDim k (l).θ = TensorCategory.premodularDim k r.θ / (a) ^ 2 := by
  classical
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  intro hl hS
  have e := dimension_of_branching k r (l) hr hl («B» := B)
    (by rw [branch_unit_over k A h, ite_eq_left rfl]) hS
  have nz := left_ne_zero_of_mul (e ▸ (hr.isUnit_premodularDim k).ne_zero :
    (a) ^ 2 * TensorCategory.premodularDim k (l).θ ≠ 0)
  rw [e, mul_div_cancel_left₀ _ nz]

/-- Restriction and projected induction intertwine both normalized
generators, using the same twist normalization in the two categories. -/
theorem normalized_branching_over [DecidableEq I] [DecidableEq J] (hr : r.IsModular k) :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    (l).IsModular k → r.sMatrix k * B = (a) • (B * (l).sMatrix k) → ∀ D ζ : k,
    let s := D⁻¹ • TensorCategory.dualSMatrix k r.θ
    let t := ζ⁻¹ • TensorCategory.twistMatrix k r.θ
    let s' := (D / (a))⁻¹ • TensorCategory.dualSMatrix k (l).θ
    let t' := ζ⁻¹ • TensorCategory.twistMatrix k (l).θ
    s * B = B * s' ∧ t * B = B * t' ∧ (B)ᵀ * s = s' * (B)ᵀ ∧ (B)ᵀ * t = t' * (B)ᵀ := by
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  intro hl hS
  exact hr.normalized_branching_of_rescaling k hl
    (premodularDim_of_sMatrix_restriction k A h r ht hr hl hS) hS
    (twist_restriction_matrix k A h r ht)

end CatLib.LocalModules
