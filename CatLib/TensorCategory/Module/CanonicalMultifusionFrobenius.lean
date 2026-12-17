/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:54:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSemisimpleTarget
public import CatLib.TensorCategory.Module.CanonicalDimensionUnimodular
public import CatLib.TensorCategory.Module.MultifusionSemisimpleDual
public import CatLib.TensorCategory.Module.FiniteFunctorCategory

/-! # Separability of the canonical algebra of a multifusion category

Semisimplicity of module endofunctors gives projectivity of the regular
bimodule. Its multiplication therefore has a bimodule section. The
unimodular Frobenius structure can then be chosen with invertible window
endomorphism, as in the corrected EGNO Corollary 7.21.19.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
set_option backward.isDefEq.respectTransparency false

section Bimodules
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type*} [Category* E] [MultifusionCategory k E] (A : Mon E)

/-- If right modules are semisimple, then so are bimodules, presented as
left actions on right modules. -/
theorem bimodules_semisimple (ss : ∀ X : RightModules A.X, IsFiniteSemisimple X) :
    ∀ X : LeftActionModules (RightModules A.X) A.X, IsFiniteSemisimple X := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let : LinearModuleCategory E (RightModules A.X) k := {
    additive_left _ := inferInstance
    linear_left _ := inferInstance
    linear_right _ := inferInstance
    rightExact_right _ := inferInstance
    leftExact_right _ := by
      let (X : E) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
      exact (exact_of_all_projective _).1 }
  let := RightExactModuleFunctor.abelian k E (RightModules A.X) (RightModules A.X)
  let e := RightExactModuleFunctor.evaluate k A A
  let : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact isFiniteSemisimple_of_equivalence e.symm
    (DualModuleCategory.endofunctors_semisimple_of_multifusion (C := E) k ss)

/-- In the two-action presentation every bimodule is projective. -/
theorem bimodule_projective (ss : ∀ X : RightModules A.X, IsFiniteSemisimple X) (P : Bimod A A) :
    Projective P :=
  ((Bimodule.actionModuleEquivalence A A).map_projective_iff P).mp
    (projective_of_semisimple (bimodules_semisimple k A ss) _)

/-- An algebra with semisimple right modules in a characteristic-zero
multifusion category is separable. -/
theorem separable_of_semisimple_modules (ss : ∀ X : RightModules A.X, IsFiniteSemisimple X) :
    IsSeparableAlgebraObject A.X := by
  let := projective_of_semisimple (bimodules_semisimple k A ss)
    ((Bimodule.toActionModules A A).obj (Bimod.regular A))
  exact Bimodule.separable_of_projective_regular A
end Bimodules

universe u v w l
variable {k : Type l} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [MultifusionCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
  (e : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ tensor C)
  (unit : 𝟙_ E ≅ T.tensor.obj.obj (𝟙_ C, 𝟙_ C))
  (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ HopfBimodule.envelopingProduct C ⋙ T.tensor.obj)
local notation "A" => HopfBimodule.envelopingAlgebra T e m

omit [IsAlgClosed k] [CharZero k] in
/-- All right modules over the canonical algebra are semisimple. -/
theorem enveloping_modules_semisimple : ∀ X : RightModules (A).X, IsFiniteSemisimple X := by
  let ex := HopfBimodule.envelopingExactAction T e m
  let h := HopfBimodule.internalHom (k := k) ex
  let W := HopfBimodule.comparisonEquivalence h ex T.tensor.obj e
  let : W.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact isFiniteSemisimple_of_equivalence W.symm (IsMultifusionCategory.semisimple (k := k))

/-- The canonical algebra of an arbitrary multifusion category is separable. -/
theorem enveloping_separable : IsSeparableAlgebraObject (A).X := by
  let : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := k)
  let := MultifusionCategory.ofSemisimple k E (T.target_semisimple
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k)))
  exact separable_of_semisimple_modules k (A) (enveloping_modules_semisimple T e m)

include unit in
/-- EGNO 7.21.19, corrected: the Frobenius structure can be chosen so that
multiplication after comultiplication is invertible, including when the
tensor unit decomposes. -/
theorem enveloping_normalized_frobenius :
    ∃ d : ComonObj (A).X, @IsFrobeniusAlgebraObject E _ _ (A).X _ d ∧
      IsIso (d.comul ≫ μ[(A).X]) := by
  exact (enveloping_normalized_iff_separable T e unit m).2 (enveloping_separable T e m)

end CatLib.CanonicalAlgebra
