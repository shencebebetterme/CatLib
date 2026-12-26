/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:21:33 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Module.HopfBimoduleTensor
public import CatLib.TensorCategory.Module.DualLeftModule
public import CatLib.TensorCategory.Distinguished.Dimension
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Linear.SchurIso

/-! # The invertible object defined by the dual regular module (EGNO (7.59))

The equivalence of 7.18.5 determines the object up to isomorphism.
We then cancel the nonzero dimension of the internal endomorphism algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits GrothendieckRing
set_option backward.isDefEq.respectTransparency false

namespace FiniteTensorCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C]

theorem fpDim_tensor (X Y : C) : fpDim k (X ⊗ Y) = fpDim k X * fpDim k Y := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  simp only [fpDim_eq_dimensionCharacter, of_tensor, map_mul]

theorem fpDim_rightDual (X : C) : fpDim k (Xᘁ : C) = fpDim k X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fpDim_eq_dimensionCharacter, fpDim_eq_dimensionCharacter]
  exact GrothendieckRing.fpDim_dual k X

/-- An object of FP dimension one is invertible even without semisimplicity. -/
theorem invertible_of_fpDim_one {X : C} (d : fpDim k X = 1) : IsTensorInvertible X := by
  have nz : ¬ IsZero X := fun h => one_ne_zero (d.symm.trans ((fpDim_eq_zero_iff k X).mpr h))
  have := RingCategory.simpleUnit (C := C) k
  obtain ⟨hm, he⟩ := coevaluation_mono_evaluation_epi X (Xᘁ : C)
    (mt (IsZero.iff_id_eq_zero X).mpr nz)
  have := isIso_of_mono_of_fpDim_eq k (η_ X (Xᘁ : C)) (by
    rw [fpDim_unit, fpDim_tensor, fpDim_rightDual, d, mul_one])
  have := isIso_of_epi_of_fpDim_eq k (ε_ X (Xᘁ : C)) (by
    rw [fpDim_unit, fpDim_tensor, fpDim_rightDual, d, mul_one])
  exact isTensorInvertible_of_pairing X (Xᘁ : C)

end FiniteTensorCategory

namespace HopfBimodule
open MonoidalLeftAction ModuleInternalHom FiniteTensorCategory
open scoped MonoidalLeftAction

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteTensorCategory k C] [FiniteTensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))
variable (ex : IsExactModuleAction E C) (J : C × C ⥤ E)
  (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)
local notation "K" => comparisonEquivalence h ex J e
local notation "B" => Modules h

local notation "A" => Mon.X (endAlgebra (h (𝟙_ C)))

/-- Endow the dual of the canonical algebra with the action (7.58). -/
def dualRegular : B :=
  RightModules.dualRegular A

/-- The object corresponding to the dual regular module. -/
def dualObject : C := (K).inverse.obj (dualRegular h)

/-- The defining isomorphism (7.59) is an isomorphism of Hopf bimodules. -/
def dualObjectIso : (freeLeft h J).obj (dualObject h ex J e) ≅ dualRegular h :=
  (freeLeftIso h J e).app _ ≪≫ (K).counitIso.app _

/-- Forgetting the module action identifies the corresponding internal Hom with the dual. -/
def dualObjectUnderlying : H (dualObject h ex J e) ≅ (H (𝟙_ C))ᘁ :=
  (rightModuleMonad A).forget.mapIso ((K).counitIso.app (dualRegular h))

include ex e in
/-- Every solution of (7.59) is isomorphic to the object just constructed. -/
def isoOfDualRegular {X : C} (a : (freeLeft h J).obj X ≅ dualRegular h) :
    X ≅ dualObject h ex J e :=
  (K).unitIso.app X ≪≫ (K).inverse.mapIso ((freeLeftIso h J e).symm.app X ≪≫ a)

include h e in
/-- The unit generates, so its internal endomorphism algebra cannot be zero. -/
theorem canonical_not_isZero : ¬ IsZero (H (𝟙_ C)) := by
  intro hz
  have := RingCategory.simpleUnit (C := C) k
  have := epi_eval_of_generator h
    (fun V => ⟨_, ((leftSection J e).app V).hom, inferInstance⟩) (𝟙_ C)
  exact Simple.not_isZero _ (IsZero.of_epi (h (𝟙_ C)).eval
    ((actionRight E (𝟙_ C)).map_isZero hz))

variable [IsAlgClosed k] [Functor.Additive (Prod.sectL C (𝟙_ C) ⋙ J)]
    (q : QuasiTensorStructure k (Prod.sectL C (𝟙_ C) ⋙ J))

include h e q in
/-- The dimension argument of p. 174 only requires the left exterior
inclusion to be quasi-tensor. It works for any candidate for (7.59). -/
theorem invertible_of_dualIso {D : C} (a : H D ≅ (H (𝟙_ C))ᘁ) : IsTensorInvertible D := by
  let i : J.obj (D, 𝟙_ C) ⊗ H (𝟙_ C) ≅ H D :=
    (rightModuleMonad A).forget.mapIso ((freeLeftIso h J e).app D)
  have pos : fpDim k (H (𝟙_ C)) ≠ 0 := mt (fpDim_eq_zero_iff k _).mp (canonical_not_isZero h J e)
  have d := fpDim_iso k (i ≪≫ a)
  rw [fpDim_tensor, fpDim_rightDual] at d
  apply invertible_of_fpDim_one k
  rw [← q.finiteFPDim_map k D]
  exact mul_right_cancel₀ pos (d.trans (one_mul _).symm)

include q in
theorem dualObject_invertible : IsTensorInvertible (dualObject h ex J e) :=
  invertible_of_dualIso h J e q (dualObjectUnderlying h ex J e)

include q in
/-- Any two choices of the defining isomorphism differ by a nonzero scalar. -/
theorem dualObjectIso_unique (a b : (freeLeft h J).obj (dualObject h ex J e) ≅ dualRegular h) :
    ∃ r : kˣ, a.hom = (r : k) • b.hom := by
  have := RingCategory.simpleUnit (C := C) k
  have := (dualObject_invertible h ex J e q).simple
  obtain ⟨he, hl, _⟩ := freeEquivalences h ex J e
  exact exists_unit_smul_iso ((bijective_algebraMap_end_map_iff k (freeLeft h J)
    (Functor.FullyFaithful.ofFullyFaithful _) _).mpr (split_of_isAlgClosed C k _)) a b

end HopfBimodule
end CatLib
