/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:16:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.DualAction
public import CatLib.TensorCategory.Module.SimpleAlgebraDual
public import CatLib.TensorCategory.Growth

/-! # Dimensions of bimodules over an exact algebra

Equation (4) and Proposition 2.7 of Etingof–Gelaki. The dimension ratio
is always integral over ℤ. The inequality requires a nonzero bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory ModuleWeight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4300
set_option synthInstance.maxSize 4096
attribute [local instance] linearModuleCategory
universe v
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*}
    [Category.{v} C] [FiniteTensorCategory k C] (A : Mon C)
set_option quotPrecheck false
open scoped ZeroObject
local notation "M" => RightModules A.X
local notation "D" => DualModuleCategory C M k
local notation "U" => (rightModuleMonad A.X).forget

/-- The ambient dimension is a positive, generally unnormalized module dimension. -/
theorem carrier_positive : Positive k C (fun X : M => fpDim k X.A) := by
  have add (S : ShortComplex M) (h : S.ShortExact) :
      fpDim k S.X₂.A = fpDim k S.X₁.A + fpDim k S.X₃.A :=
    fpDim_shortExact k (S.map (U)) (h.map_of_exact (U))
  refine ⟨⟨fun e => fpDim_iso k ((U).mapIso e),
    fun h => (fpDim_eq_zero_iff k _).mpr ((U).map_isZero h),
    fun S h => (add S h).le,fun X Y => fpDim_tensor k X Y.A⟩,?_,add⟩
  intro X nz
  apply fpDim_of_nonzero k
  intro z
  exact nz ((IsZero.iff_id_eq_zero X).mpr (Monad.Algebra.Hom.ext (z.eq_of_tgt _ _)))

/-- The right adjoint to translation of the regular module is forgetful. -/
def regular_represents (X : M) :
    ModuleInternalHom C (RightModules.regular A.X) X X.A where
  homEquiv {T} := ((RightModules.freeAdjunction A.X).homEquiv T X).symm
  homEquiv_comp {T T'} f g := by
    have e := (RightModules.freeAdjunction A.X).homEquiv_naturality_left_symm f
      (show T' ⟶ (U).obj X from g)
    apply Monad.Algebra.Hom.ext
    refine (congrArg Monad.Algebra.Hom.f e).trans ?_
    change (f ▷ A.X) ≫ _ = (f ⊗ₘ 𝟙 A.X) ≫ _
    rw [tensorHom_id]
    rfl

/-- The scale comparing the ambient dimension to the normalized module
dimension is the square root of the dimension of the algebra. -/
theorem carrier_scale (tr : TransitiveAction C (RightModules A.X)) (nz : ¬ IsZero A.X)
    {d : RightModules A.X → ℝ} (a : Normalized k C d) (X : M) :
    fpDim k X.A = √(fpDim k A.X) * d X := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  have h : ¬ IsZero (RightModules.regular A.X) := fun z => nz ((U).map_isZero z)
  have u : fpDim k A.X = d (RightModules.regular A.X) ^ 2 := by
    rw [sq]
    exact a.internal_dim tr h (regular_represents k A _)
  rw [a.internal_dim tr h (regular_represents k A X),u,Real.sqrt_sq (a.pos h).le]

variable (ex : IsExactModuleAction C (RightModules A.X))
    (ind : IsIndecomposableModuleCategory k C (RightModules A.X))

/-- Evaluation at the regular right module identifies the bimodule Y
with the value of its endofunctor. -/
def asDual (Y : Bimod A A) : D :=
  mop ((RightExactModuleFunctor.evaluate k A A).inverse.obj ((toActionModules A A).obj Y))

/-- The ambient dimension of a bimodule is its dual dimension times
the ambient dimension of the algebra. -/
theorem carrier_dimension [Nonempty (SimpleClass M)] (Y : Bimod A A) :
    letI := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
    letI := DualModuleCategory.finiteTensorOfExact k ex ind
    fpDim k Y.X = fpDim k (asDual k A Y) * fpDim k A.X := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := DualModuleCategory.finiteTensorOfExact k ex ind
  let e := (RightExactModuleFunctor.evaluate k A A).counitIso.app ((toActionModules A A).obj Y)
  let t := (U).mapIso ((leftActionMonad (M) A.X).forget.mapIso e)
  exact (fpDim_iso k t.symm).trans ((carrier_positive k A).dual_dimension ex ind
    (asDual k A Y) (RightModules.regular A.X))

include ex ind in
open GrothendieckRing in
theorem integral_ratio (nz : ¬ IsZero A.X) (Y : Bimod A A) :
    IsIntegral ℤ (fpDim k Y.X / fpDim k A.X) ∧
      (1 ≤ fpDim k Y.X / fpDim k A.X ↔ ¬ IsZero Y.X) := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  have h : ¬ IsZero (RightModules.regular A.X) := fun z => nz ((U).map_isZero z)
  have fin := (RightModules.finiteAbelian_of_preservesFiniteColimits k A.X).toLocallyFinite
  obtain ⟨i,_,_⟩ := (fin.finite_length (RightModules.regular A.X)).exists_epi_simple h
  let : Nonempty (SimpleClass (M)) := ⟨i⟩
  let := DualModuleCategory.finiteTensorOfExact k ex ind
  have p := fpDim_of_nonzero k nz
  have eq : fpDim k Y.X / fpDim k A.X = fpDim k (asDual k A Y) :=
    (div_eq_iff p.ne').mpr (carrier_dimension k A ex ind Y)
  constructor
  · let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
    let := Fintype.ofFinite (SimpleClass (D))
    rw [eq,fpDim_eq_dimensionCharacter]
    exact (compositionPositiveBasis k).fpDim_integral (compositionPositiveBasis_isUnital k)
      (compositionPositiveBasis_isTransitive k) _
  · constructor
    · intro q z
      rw [(fpDim_eq_zero_iff k _).mpr z,zero_div] at q
      exact (not_le_of_gt zero_lt_one) q
    · intro q
      rw [eq]
      apply one_le_fpDim_of_nonzero k
      intro z
      rw [(fpDim_eq_zero_iff k _).mpr z] at eq
      exact (div_pos (fpDim_of_nonzero k q) p).ne' eq

/-- The literal lower bound for every Y fails even over a nonzero
exact algebra. The zero bimodule has ratio zero. -/
theorem zero_ratio : ∃ Y : Bimod A A, fpDim k Y.X / fpDim k A.X = 0 := by
  let Y : Bimod A A := {
    X := 0
    actLeft := 0
    one_actLeft := (isZero_zero C).eq_of_tgt _ _
    left_assoc := (isZero_zero C).eq_of_tgt _ _
    actRight := 0
    actRight_one := (isZero_zero C).eq_of_tgt _ _
    right_assoc := (isZero_zero C).eq_of_tgt _ _
    middle_assoc := (isZero_zero C).eq_of_tgt _ _ }
  exact ⟨Y,by rw [(fpDim_eq_zero_iff k Y.X).mpr (isZero_zero C),zero_div]⟩

end CatLib.Bimodule
