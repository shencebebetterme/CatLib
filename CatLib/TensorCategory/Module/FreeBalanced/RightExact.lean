/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:13:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.SplitProduct
public import CatLib.CategoryTheory.Abelian.Topologizing.Exact

/-! # Passing from linear to right exact balanced products -/
@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M N P D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* P] [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {T : BalancedBifunctor C M N P} {L : ObjectProperty M} {Q : ObjectProperty P}

variable [Abelian M] [Abelian N] [Abelian P] [Abelian D]
    {k : Type*} [Field k] [Linear k M] [Linear k N] [Linear k P] [Linear k D]

theorem linear_of_rex {B : BalancedBifunctor C M N D}
    (h : rightExactBalanced C M N D k B) : bilinearBalanced k B :=
  ⟨fun n => ⟨rightExactFunctor_le_additiveFunctor _ _ _ (h.1 n).1,(h.1 n).2⟩,
    fun m => ⟨rightExactFunctor_le_additiveFunctor _ _ _ (h.2 m).1,(h.2 m).2⟩⟩

variable (t : rightExactBalanced C M N P k T)
    (u : (balancedRestriction D T (linear_of_rex t)).IsEquivalence)

include u in
theorem rex_of_linear
    (pres : ∀ (F : P ⥤ D), F.Additive → rightExactBalanced C M N D k (T.postcompose F) →
      PreservesFiniteColimits F) :
    (relativeDeligneRestriction D k ⟨T,t⟩).IsEquivalence := by
  let R := balancedRestriction D T (linear_of_rex t)
  let J (F : RightExactLinearFunctor k P D) : (linearFunctors k P D).FullSubcategory :=
    ⟨F.obj,rightExactFunctor_le_additiveFunctor _ _ _ F.property.1,F.property.2⟩
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro F G a b h
    have w : R.map (ObjectProperty.homMk (X := J F) (Y := J G) a.hom) =
        R.map (ObjectProperty.homMk b.hom) := ObjectProperty.hom_ext _ (congrArg (·.hom) h)
    exact ObjectProperty.hom_ext _ (congrArg (·.hom) (R.map_injective w))
  · intro F G a
    let x : R.obj (J F) ⟶ R.obj (J G) := ObjectProperty.homMk a.hom
    exact ⟨ObjectProperty.homMk (R.preimage x).hom,
      ObjectProperty.hom_ext _ (congrArg (·.hom) (R.map_preimage x))⟩
  · intro B
    let X : (bilinearBalanced (C := C) (M := M) (N := N) (D := D) k).FullSubcategory :=
      ⟨B.obj,linear_of_rex B.property⟩
    let F := R.objPreimage X
    let e : T.postcompose F.obj ≅ B.obj := (ObjectProperty.ι _).mapIso (R.objObjPreimageIso X)
    have a : rightExactBalanced C M N D k (T.postcompose F.obj) := by
      have h := forget.mapIso e.symm
      constructor
      · intro n
        let i : B.obj.first n ≅ (T.postcompose F.obj).first n := Functor.isoWhiskerLeft (Prod.sectL M n) h
        have : PreservesFiniteColimits (B.obj.first n) := (B.property.1 n).1
        exact ⟨preservesFiniteColimits_of_natIso i,(R.obj F).property.1 n |>.2⟩
      · intro m
        let i : B.obj.second m ≅ (T.postcompose F.obj).second m := Functor.isoWhiskerLeft (Prod.sectR m N) h
        have : PreservesFiniteColimits (B.obj.second m) := (B.property.2 m).1
        exact ⟨preservesFiniteColimits_of_natIso i,(R.obj F).property.2 m |>.2⟩
    exact ⟨⟨F.obj,pres _ F.property.1 a,F.property.2⟩,⟨ObjectProperty.isoMk _ e⟩⟩

namespace Splitting
variable {I : Type*} {A : I → Topologizing M} {E : I → Topologizing P}
    (r : Topologizing.Decomposition E) (s : ∀ i, Splitting T (A i).obj (E i).obj)

include r s in
omit [Abelian N] in
theorem rightExact [∀ i, PreservesFiniteColimits (s i).R] (F : P ⥤ D) [F.Additive]
    (h : ∀ m, PreservesFiniteColimits (T.second m ⋙ F)) : PreservesFiniteColimits F := by
  apply r.rightExact
  intro i
  have : PreservesFiniteColimits ((s i).R ⋙ T.second (s i).U ⋙ F) := inferInstance
  exact preservesFiniteColimits_of_natIso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (s i).v.symm F)

include r s in
omit [Abelian N] in
theorem leftExact [∀ i, PreservesFiniteLimits (s i).R] (F : P ⥤ D) [F.Additive]
    (h : ∀ m, PreservesFiniteLimits (T.second m ⋙ F)) : PreservesFiniteLimits F := by
  apply r.leftExact
  intro i
  have : PreservesFiniteLimits ((s i).R ⋙ T.second (s i).U ⋙ F) := inferInstance
  exact preservesFiniteLimits_of_natIso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (s i).v.symm F)

end Splitting
end CatLib.BalancedBifunctor
