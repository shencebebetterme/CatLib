/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:22:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.LeftExactEnd
public import CatLib.CategoryTheory.Monoidal.ActionEquiv
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.TensorCategory.Module.ActionFirstExact

/-! # Linear module categories as tensor functors (EGNO 7.3.3)

The source of the correspondence uses Definition 7.3.1. On the target side,
exactness means preservation of finite limits and colimits *in* `Endₗ(M)`.
Only finite limits are used to pass back through evaluation. Duality then
gives right exactness in the acting variable, while both adjoints give
exactness in the module variable.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Postcompose with a full monoidal subcategory inclusion, retaining the
original structure maps on the nose. This is inverse to `monoidalLift` on
the underlying data. -/
@[instance_reducible] def monoidalInclusion {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (P : ObjectProperty D) [P.IsMonoidal]
    (F : C ⥤ P.FullSubcategory) [F.Monoidal] : (F ⋙ P.ι).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := P.ι.mapIso (Functor.Monoidal.εIso F)
    μIso := fun X Y => P.ι.mapIso (Functor.Monoidal.μIso F X Y)
    μIso_hom_natural_left := fun f Y => congrArg (P.ι.map) (Functor.LaxMonoidal.μ_natural_left F f Y)
    μIso_hom_natural_right := fun X f => congrArg (P.ι.map) (Functor.LaxMonoidal.μ_natural_right F X f)
    associativity := fun X Y Z => congrArg (P.ι.map) (Functor.LaxMonoidal.associativity F X Y Z)
    left_unitality := fun X => congrArg (P.ι.map) (Functor.LaxMonoidal.left_unitality F X)
    right_unitality := fun X => congrArg (P.ι.map) (Functor.LaxMonoidal.right_unitality F X) }

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [Abelian C] [Linear k C] [MonoidalCategory C] [Abelian M] [Linear k M]

/-- Structures on a fixed linear abelian category, including the axioms of 7.3.1. -/
abbrev LinearModuleStructure :=
  { a : MonoidalLeftAction C M // letI := a; LinearModuleCategory C M k }

/-- An exact linear strong monoidal functor into `Endₗ(M)`. No rigidity or
multiring structure is required on the target. -/
abbrev LeftExactEnd.TensorFunctor :=
  { G : Σ F : C ⥤ LeftExactEnd k M, F.Monoidal //
    G.1.Linear k ∧ PreservesFiniteLimits G.1 ∧ PreservesFiniteColimits G.1 }

namespace LinearModuleStructure

variable [RigidCategory C]

section Curry
variable [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- The curried module action takes values in left exact linear endofunctors. -/
def curry : C ⥤ LeftExactEnd k M :=
  (leftExactEnd k M).lift (curriedActionMop C M)
    (fun X => ⟨(actionLeft_exact (M := M) X).1, LinearModuleCategory.linear_left (k := k) X⟩)

instance : (curry k C M).Monoidal :=
  monoidalLift (leftExactEnd k M) (curriedActionMop C M)
    (fun X => ⟨(actionLeft_exact (M := M) X).1, LinearModuleCategory.linear_left (k := k) X⟩)

instance : (curry k C M).Linear k where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    apply MonoidalOpposite.hom_ext
    apply NatTrans.ext
    funext m
    exact (actionRight C m).map_smul r f

instance : PreservesFiniteLimits (curry k C M) := by
  have : PreservesFiniteLimits (curry k C M ⋙ LeftExactEnd.forget k M) :=
    preservesFiniteLimits_of_evaluation _ fun m => LinearModuleCategory.leftExact_right (k := k) m
  exact preservesFiniteLimits_of_reflects_of_preserves _ (LeftExactEnd.forget k M)

instance : PreservesFiniteColimits (curry k C M) := by
  have : PreservesFiniteColimits (curry k C M ⋙ LeftExactEnd.forget k M) :=
    preservesFiniteColimits_of_evaluation _ fun m => LinearModuleCategory.rightExact_right (k := k) m
  exact preservesFiniteColimits_of_reflects_of_preserves _ (LeftExactEnd.forget k M)

end Curry

variable [MonoidalPreadditive C] [IsMultitensorCategory k C] [LocallyFinite k M]

/-- Restrict the construction of 7.1.3 along the full monoidal inclusion. -/
@[instance_reducible] def action (F : C ⥤ LeftExactEnd k M) [F.Monoidal] :
    MonoidalLeftAction C M :=
  letI := monoidalInclusion (leftExactEnd k M) F
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ (leftExactEnd k M).ι)

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [IsMultitensorCategory k C]
  [LocallyFinite k M] in
/-- EGNO 7.3.3, footnote. Every value of a strong monoidal functor out of
a rigid category is exact, by the two action adjunctions. -/
theorem obj_exact (F : C ⥤ LeftExactEnd k M) [F.Monoidal] (X : C) :
    PreservesFiniteLimits (F.obj X).obj.unmop ∧ PreservesFiniteColimits (F.obj X).obj.unmop := by
  let := action k C M F
  exact actionLeft_exact (M := M) X

omit [LocallyFinite k M] in
/-- Every evaluation of this particular functor is exact, even though
evaluation alone is only known to preserve finite limits. -/
theorem eval_exact (F : C ⥤ LeftExactEnd k M) [F.Monoidal]
    [PreservesFiniteLimits F] (m : M) :
    PreservesFiniteLimits (F ⋙ LeftExactEnd.eval k M m) ∧
      PreservesFiniteColimits (F ⋙ LeftExactEnd.eval k M m) := by
  let := action k C M F
  have lim (n : M) : PreservesFiniteLimits (actionRight C n) :=
    inferInstanceAs (PreservesFiniteLimits (F ⋙ LeftExactEnd.eval k M n))
  exact ⟨lim m, actionRight_preservesFiniteColimits (C := C) k m⟩

/-- In the reverse direction, the left exact half of exactness already suffices. -/
theorem linear_action (F : C ⥤ LeftExactEnd k M) [F.Monoidal] [F.Linear k]
    [PreservesFiniteLimits F] :
    letI := action k C M F
    LinearModuleCategory C M k := by
  let := action k C M F
  refine { additive_left := ?_, linear_left := ?_, linear_right := ?_,
           leftExact_right := fun m => (eval_exact k C M F m).1,
           rightExact_right := fun m => (eval_exact k C M F m).2 }
  · intro X
    have := (actionLeft_exact (M := M) X).1
    exact Functor.additive_of_preserves_binary_products _
  · exact fun X => (F.obj X).property.2
  · intro m
    constructor
    intro X Y f r
    exact congrArg (fun t => t.hom.unmop.app m) (F.map_smul r f)

end LinearModuleStructure

variable [RigidCategory C] [MonoidalPreadditive C] [IsMultitensorCategory k C] [LocallyFinite k M]

open LinearModuleStructure in
/-- EGNO 7.3.3. The isomorphisms encoding the action associator and unit
round-trip along with the functors. -/
def linearModuleCategoryEquiv : LinearModuleStructure k C M ≃ LeftExactEnd.TensorFunctor k C M where
  toFun a := by
    letI := a.val
    have : LinearModuleCategory C M k := a.property
    exact ⟨⟨curry k C M, inferInstance⟩, inferInstance, inferInstance, inferInstance⟩
  invFun G := by
    letI := G.val.2
    have := G.property.1
    have := G.property.2.1
    exact ⟨action k C M G.val.1, linear_action k C M G.val.1⟩
  left_inv a := Subtype.ext ((monoidalLeftActionEquiv C M).left_inv a.val)
  right_inv _ := Subtype.ext rfl

end CatLib
