/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:23:44 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveEvaluation
public import CatLib.CategoryTheory.Abelian.GeneratorComparison
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # Monadicity of evaluation at a projective generator -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [LocallyFinite k M] [Abelian N] [Linear k N]
    (P : M) [Projective P] (p : IsSeparator P)
local notation "R" => RightExactLinearFunctor k M N

variable (N) in
/-- Evaluation in the category of right exact linear functors. -/
abbrev ev := (rightExactLinear k M N).ι ⋙ (evaluation M N).obj P

instance ev_colimits : PreservesFiniteColimits (ev k N P) := ⟨fun _ _ _ => inferInstance⟩

def yoneda (n : N) (F : R) : (probe k P n ⟶ F) ≃ (n ⟶ (ev k N P).obj F) where
  toFun f := column k P n ≫ f.hom.app P
  invFun f := extend (F := F) f
  left_inv _ := probe_ext (column_extend _)
  right_inv := column_extend

theorem yoneda_natural (n : N) (F G : R) (g : F ⟶ G) (f : probe k P n ⟶ F) :
    yoneda k P n G (f ≫ g) = yoneda k P n F f ≫ (ev k N P).map g :=
  (Category.assoc _ _ _).symm

variable (N) in
def free : N ⥤ RightExactLinearFunctor k M N :=
  Adjunction.leftAdjointOfEquiv (yoneda k P) (yoneda_natural k P)

variable (N) in
def adj : free k N P ⊣ ev k N P :=
  Adjunction.adjunctionOfEquivLeft (yoneda k P) (yoneda_natural k P)

include k p in
omit [Projective P] in
theorem generates : GeneratesByFiniteSums P := fun X =>
  ⟨_,_,FiniteRightAdjoint.epi_basisDesc k P X p⟩

include p in
omit [Projective P] in
theorem faithful : (ev k N P).Faithful := by
  constructor
  intro F G f g w
  let : PreservesFiniteColimits F.obj := F.property.1
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  exact ObjectProperty.hom_ext _ (TensorPresentation.natTrans_ext P (generates k P p) w)

include p in
theorem reflects : (ev k N P).ReflectsIsomorphisms := by
  constructor
  intro F G f e
  let : PreservesFiniteColimits F.obj := F.property.1
  let : PreservesFiniteColimits G.obj := G.property.1
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : G.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
  let : IsIso (f.hom.app P) := e
  let : IsIso ((rightExactLinear k M N).ι.map f) := TensorPresentation.isIso_of_generator (generates k P p) f.hom
  exact isIso_of_reflects_iso f (rightExactLinear k M N).ι


end CatLib.ProjectiveEvaluation

namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe v
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A conservative right adjoint preserving finite colimits exhibits the source
as algebras for a right exact monad. Shrinking the hom types allows the base
category to live in a smaller hom universe than the source. -/
@[instance_reducible] def abelianOfConservativeRightAdjoint
    {A B : Type*} [Category.{v} A] [Category* B] [Abelian A]
    [Preadditive B] [HasFiniteProducts B] [HasFiniteColimits B]
    {L : A ⥤ B} {U : B ⥤ A} (a : L ⊣ U) [U.Faithful] [U.ReflectsIsomorphisms]
    [PreservesFiniteColimits U] : Abelian B := by
  let : LocallySmall.{v} B := locallySmall_of_faithful U
  let e := ShrinkHoms.equivalence.{v} B
  let b := a.comp e.toAdjunction
  let V := e.inverse ⋙ U
  let : HasFiniteColimits (ShrinkHoms B) :=
    ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  let : Monad.PreservesColimitOfIsReflexivePair V := ⟨fun _ _ => inferInstance⟩
  let := (Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms b).eqv
  let := a.isLeftAdjoint
  let : PreservesFiniteColimits (b.toMonad : A ⥤ A) :=
    inferInstanceAs (PreservesFiniteColimits ((L ⋙ e.functor) ⋙ V))
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (b.toMonad : A ⥤ A)
  let := (b.toMonad : A ⥤ A).additive_of_preservesBinaryBiproducts
  exact abelianOfEquivalence (e.functor ⋙ Monad.comparison b)

end CatLib
