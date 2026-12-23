/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:34:42 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualEvaluation
public import CatLib.TensorCategory.Module.MoritaRestrictAlong
public import CatLib.TensorCategory.Module.DualCenterBraiding

/-! # Transposing a specified model of the module dual -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RestrictAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {A D M : Type*}
    [Category.{v} A] [Category.{v} D] [Category.{v} M]
    [FiniteTensorCategory k A] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [s : MonoidalLeftAction A M] [LinearModuleCategory A M k]
    (a : DualModel k A M D) (nz : ∃ m : M, ¬ IsZero m)

variable [FiniteAbelianCategory k M] (ex : IsExactModuleAction A M)

/-- Transpose a tensor model using the canonical double-centralizer
functor. Both equivalences act on the same underlying module. -/
def transpose (nz : ∃ m : M, ¬ IsZero m) :
    letI := a.evalAction
    letI := a.evalLinear ex
    DualModel k D M A := by
  let := a.monoidal
  let := a.evalAction
  let := a.evalLinear ex
  let := doubleDualIsEquivalenceOfFaithful k (faithful_of_nonzero (C := A) k nz)
  let := restrictionExact_isEquivalence a.equiv.functor M M k
  let R := dualTensorFunctor k a.equiv.functor M
  let : R.IsEquivalence :=
    (reversedEquivalence (restrictionExact a.equiv.functor M M k).asEquivalence).isEquivalence_functor
  let F := doubleDualAction k A M ⋙ R
  let : F.Additive := F.additive_of_preserves_binary_products
  refine ⟨F.asEquivalence,(inferInstance : F.Monoidal),(inferInstance : F.Additive),?_⟩
  constructor
  intro X Y g w
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (actionRight A m).map_smul w g

/-- Agreement of the two separate actions and their constraints determines the full action. -/
theorem action_ext {P N : Type*} [Category* P] [Category* N]
    [MonoidalCategory P] (u t : MonoidalLeftAction P N)
    (h : u.actionObj = t.actionObj)
    (l : HEq (@u.actionHomLeft) (@t.actionHomLeft))
    (r : HEq (@u.actionHomRight) (@t.actionHomRight))
    (a : HEq u.actionAssocIso t.actionAssocIso)
    (b : HEq u.actionUnitIso t.actionUnitIso) : u = t := by
  have z := @u.actionHom_def
  have w := @t.actionHom_def
  obtain @⟨⟨o,i,j,f,x,y⟩,_,_,_,_,_,_,_,_,_,_,_⟩ := u
  obtain @⟨⟨p,k',g,d,c,e⟩,_,_,_,_,_,_,_,_,_,_,_⟩ := t
  change o = p at h
  subst p
  cases l
  cases r
  cases a
  cases b
  have : @f = @d := by
    funext _ _ _ _ s t
    exact (z s t).trans (w s t).symm
  subst d
  rfl

section
variable {U L : Type*} [Category.{v} U] [MonoidalCategory U] [RigidCategory U]
    [Category.{v} L] [Abelian L] [Linear k L] [t : MonoidalLeftAction U L]
    [∀ X : U, (actionLeft L X).Linear k]

/-- For any tensor functor to the commutant the twice-restricted
action agrees with the original one, including its associator. -/
theorem restricted_action {P : Type*} [Category* P] [MonoidalCategory P]
    (F : P ⥤ DualModuleCategory U L k) [F.Monoidal] :
    letI := RestrictAction.action F L
    RestrictAction.action (doubleDualAction k U L ⋙ dualTensorFunctor k F L) L = t := by
  let := RestrictAction.action F L
  refine action_ext _ _ rfl HEq.rfl HEq.rfl ?_ ?_
  · apply heq_of_eq
    funext X Y m
    apply Iso.ext
    change (((αₗ X Y m).hom ≫ 𝟙 _) ≫ 𝟙 _) = _
    simp
  · apply heq_of_eq
    funext m
    apply Iso.ext
    change (((λₗ[U] m).hom ≫ 𝟙 _) ≫ 𝟙 _) = _
    simp

end

/-- The bidual evaluation recovers the given action including both
structural isomorphisms. -/
theorem transpose_action :
    letI := a.evalAction
    letI := a.evalLinear ex
    (a.transpose ex nz).evalAction = s := by
  let := a.evalAction
  let := a.evalLinear ex
  let := a.monoidal
  exact restricted_action a.equiv.functor

end CatLib.RelativeSequence.DualModel
