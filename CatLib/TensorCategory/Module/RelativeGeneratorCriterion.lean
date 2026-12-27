/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:20:54 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.GeneratorEquivalence
public import CatLib.CategoryTheory.Abelian.Endomorphisms.FiniteHoms
public import CatLib.TensorCategory.Module.RelativeContractionEquiv
public import CatLib.TensorCategory.Module.RelativeMiddleGenerator
public import CatLib.TensorCategory.Module.RelativeDeligneTarget

/-! # Recognizing relative products on a generating pair

For finite module categories one need only verify the contraction formula
on endomorphisms of a single generating pair whose image is a projective
generator. Comparison with the algebra model then gives the universal
property, with the original balanced functor as its tensor functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open BalancedBifunctor
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe v u

section
variable {k : Type*} [Field k] {C M N P : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [Category* P] [Abelian P] [Linear k P]

/-- Retain the chosen comparison on the nose when changing the balanced pairing. -/
def ofTensorIso (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (R : RightExactBalancedFunctor C M N P k) (e : T.tensor.obj ≅ R.obj) :
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k where
  tensor := R
  universal D _ _ _ := by
    let := T.universal D
    apply Functor.isEquivalence_of_iso (F := relativeDeligneRestriction D k T.tensor)
    refine NatIso.ofComponents (fun F => ObjectProperty.isoMk _
      ((postcomposition F.obj).mapIso e)) ?_
    intro F G a
    apply ObjectProperty.hom_ext
    apply BalancedBifunctor.Hom.ext
    ext p
    exact (a.hom.naturality (e.hom.hom.app p)).symm

end

section

variable {k : Type*} [Field k] {C : Type v} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M N P Q : Type v} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [Category.{v} P] [Abelian P] [Linear k P] [LocallyFinite k P]
    [Category.{v} Q] [Abelian Q] [Linear k Q] [LocallyFinite k Q]
    (R : RightExactBalancedFunctor C M N P k)
    {m : M} {n : N} [Projective m] [Projective n] (hm : IsSeparator m) (hn : IsSeparator n)
    [Projective (R.obj.toFunctor.obj (m,n))] (hs : IsSeparator (R.obj.toFunctor.obj (m,n)))
    {Y : C} (a : ModuleInternalHom C n n Y)
    (b : Function.Bijective (fun f : m ⟶ m ⊙ᵣ Y => R.obj.contract Y f a.eval))

include hm hn hs b in
theorem lift_equivalence_of_generator
    (T : RelativeDeligneTensorProduct.{v,v} (C := C) (M := M) (N := N) (P := Q) k) :
    (T.lift R).obj.IsEquivalence := by
  let X := T.tensor.obj.toFunctor.obj (m,n)
  let F := (T.lift R).obj
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift R).property.1
  let : F.Linear k := (T.lift R).property.2
  let : PreservesFiniteColimits F := (T.lift R).property.1
  let i : F.obj X ≅ R.obj.toFunctor.obj (m,n) := (BalancedBifunctor.forget.mapIso (T.liftIso R)).app (m,n)
  let : Projective X := T.projective_tensor m n
  let : Projective (F.obj X) := Projective.of_iso i.symm inferInstance
  have s : IsSeparator (F.obj X) := by
    apply (isSeparator_def _).mpr
    intro U V f g h
    apply (isSeparator_def _).mp hs
    intro u
    apply (cancel_epi i.hom).mp
    rw [← assoc, ← assoc, h]
  refine TensorPresentation.isEquivalence_of_generator
    (Endomorphisms.generates k X (T.pair_separator hm hn)) F k
    (Endomorphisms.generates k (F.obj X) s) ?_
  have w (f : m ⟶ m ⊙ᵣ Y) :
      F.map (T.tensor.obj.contract Y f a.eval) ≫ i.hom = i.hom ≫ R.obj.contract Y f a.eval := by
    rw [← postcompose_contract]
    exact (T.liftIso R).hom.contract_naturality Y f a.eval
  constructor
  · intro f g e
    obtain ⟨x, rfl⟩ := (T.contract_bijective m m a).2 f
    obtain ⟨y, rfl⟩ := (T.contract_bijective m m a).2 g
    have r : x = y := b.1 ((cancel_epi i.hom).mp
      ((w x).symm.trans ((congrArg (· ≫ i.hom) e).trans (w y))))
    subst y
    rfl
  · intro f
    obtain ⟨x, hx⟩ := b.2 (i.inv ≫ f ≫ i.hom)
    refine ⟨T.tensor.obj.contract Y x a.eval, (cancel_mono i.hom).mp ?_⟩
    exact (w x).trans ((congrArg (i.hom ≫ ·) hx).trans (i.hom_inv_id_assoc _))

include hm hn hs b in
def ofGeneratingPair : RelativeDeligneTensorProduct.{v,v} (C := C) (M := M) (N := N) (P := P) k := by
  let ex := exists_finite_bimoduleModel.{v,v,v,v,v,v} (C := C) (M := M) (N := N) k
  let A := ex.choose
  let B := ex.choose_spec.choose
  let := ex.choose_spec.choose_spec.1
  let T := ex.choose_spec.choose_spec.2.some
  let := lift_equivalence_of_generator R hm hn hs a b T
  let : (T.lift R).obj.Linear k := (T.lift R).property.2
  exact (T.ofTargetEquivalence (T.lift R).obj).ofTensorIso R (T.liftIso R)

end
end CatLib.RelativeDeligneTensorProduct
