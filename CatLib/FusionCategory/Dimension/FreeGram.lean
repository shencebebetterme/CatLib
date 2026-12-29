/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:34:26 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.AlgebraModuleDual
public import CatLib.FusionCategory.Dimension.VirtualSimple
public import CatLib.FusionCategory.ModuleIndecomposable

/-! # Simple dimensions in the Morita dual from free bimodule pairings -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (A : Mon C)
local notation "D" => DualModuleCategory C (RightModules A.X) k

/-- The virtual sum of `b` units and free bimodules with coefficients
`a` is simple if its Gram norm is one and its dimension is positive.
All numerical inputs are calculated in the original category. -/
theorem simple_of_free_gram [Simple (RightModules.regular A.X)]
    (sep : IsSeparableAlgebraObject A.X)
    {J : Type*} [Fintype J] (X : J → C) (a : J → ℤ) (b : ℤ)
    (gram : b^2 + (∑ j, ∑ l, a j * a l *
        (Module.finrank k (X j ⟶ A.X ⊗ (X l ⊗ A.X)) : ℤ)) +
        2*b * ∑ j, a j * (Module.finrank k (X j ⟶ A.X) : ℤ) = 1)
    {d : ℝ} (dim : (b : ℝ) + ∑ j, (a j : ℝ) * (fusionFPDim k A.X * fusionFPDim k (X j)) = d)
    (pos : 0 < d) :
    letI : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
    let irr := RightModules.indecomposable_of_simple_regular A.X
      (RightModules.semisimple_of_fusion k sep) (inferInstance)
    letI := algebraModuleFusion k A sep irr
    letI := (algebraModuleFusion k A sep irr).rigid
    ∃ i : SimpleClass (D), fusionFPDim k i.rep = d := by
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_simple_regular A.X
    (RightModules.semisimple_of_fusion k sep) (inferInstance)
  let := algebraModuleFusion k A sep irr
  let := (algebraModuleFusion k A sep irr).rigid
  let T := leftActionMonad (RightModules A.X) A.X
  let E := algebraPresentation k A
  let V := algebraCarrier k A
  let F := ((rightModuleMonad A.X).free ⋙ T.free) ⋙ E.inverse
  let adj : F ⊣ V := algebraFreeAdjunction k A
  let := adj.isLeftAdjoint
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ F
    (inferInstanceAs (PreservesFiniteColimits F))
  let : F.Linear k := ModuleAdjunction.leftAdjoint_kLinear k adj
  let e (Y : C) : V.obj (F.obj Y) ≅ A.X ⊗ (Y ⊗ A.X) :=
    (T.forget ⋙ (rightModuleMonad A.X).forget).mapIso (E.counitIso.app _)
  have free (Y : C) : fusionFPDim k (F.obj Y) = fusionFPDim k A.X * fusionFPDim k Y := by
    have nz : fusionFPDim k A.X ≠ 0 := by
      have h := Simple.not_isZero (RightModules.regular A.X)
      apply ne_of_gt
      apply fusionFPDim_pos_of_nonzero
      intro z
      exact h ((IsZero.iff_id_eq_zero _).mpr (Monad.Algebra.Hom.ext (z.eq_of_src _ _)))
    have ev : fusionFPDim k (V.obj (F.obj Y)) = fusionFPDim k (F.obj Y) * fusionFPDim k A.X :=
      fpDim_evaluation k A irr sep (F.obj Y) (RightModules.regular A.X)
    apply mul_right_cancel₀ nz
    rw [← ev,fusionFPDim_iso k (e Y),fusionFPDim_tensor,fusionFPDim_tensor,mul_assoc]
  have pair (j l : J) : Module.finrank k (F.obj (X j) ⟶ F.obj (X l)) =
      Module.finrank k (X j ⟶ A.X ⊗ (X l ⊗ A.X)) := by
    rw [← (LinearAdjunction.homEquiv k adj (X j) (F.obj (X l))).finrank_eq]
    exact (Linear.homCongr k (Iso.refl _) (e (X l))).finrank_eq
  have unit (j : J) : Module.finrank k (F.obj (X j) ⟶ 𝟙_ (D)) = Module.finrank k (X j ⟶ A.X) :=
    (LinearAdjunction.homEquiv k adj (X j) (𝟙_ (D))).finrank_eq.symm
  apply FusionCategory.simple_of_gram_with_unit k (fun j => F.obj (X j)) a b _ _ pos
  · simp_rw [pair,unit]
    exact gram
  · simp_rw [free]
    exact dim

end CatLib.DualModuleCategory
