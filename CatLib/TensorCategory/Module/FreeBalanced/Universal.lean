/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:38:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Compare

/-! # The balanced product universal for all bilinear functors -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I C M N P D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* P] [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [Preadditive M] [Preadditive N] [Preadditive P] [Preadditive D]
    (k : Type*) [Field k] [Linear k M] [Linear k N] [Linear k P] [Linear k D]

def linearFunctors (P D : Type*) [Category* P] [Category* D] [Preadditive P] [Preadditive D]
    [Linear k P] [Linear k D] : ObjectProperty (P ⥤ D) := fun F => F.Additive ∧ F.Linear k

def bilinearBalanced : ObjectProperty (BalancedBifunctor C M N D) :=
  fun B => (∀ n, linearFunctors k M D (B.first n)) ∧ (∀ m, linearFunctors k N D (B.second m))

variable (D) {k} (T : BalancedBifunctor C M N P) (t : bilinearBalanced k T)

include t in
theorem bilinear_post (F : P ⥤ D) (h : linearFunctors k P D F) :
    bilinearBalanced k (T.postcompose F) := by
  obtain ⟨a,b⟩ := h
  constructor
  · intro n
    obtain ⟨p,q⟩ := t.1 n
    change linearFunctors k _ _ (T.first n ⋙ F)
    exact ⟨inferInstance,inferInstance⟩
  · intro m
    obtain ⟨p,q⟩ := t.2 m
    change linearFunctors k _ _ (T.second m ⋙ F)
    exact ⟨inferInstance,inferInstance⟩

def balancedRestriction : (linearFunctors k P D).FullSubcategory ⥤
    (bilinearBalanced (C := C) (M := M) (N := N) (D := D) k).FullSubcategory :=
  ObjectProperty.lift _ ((linearFunctors k P D).ι ⋙ T.restrict D)
    (fun F => bilinear_post D T t F.obj F.property)

namespace BalancedBifunctor.Free
variable {D} {U : I → M} (b : SumGenerators.Free (orbit C U))
    (d : SumGenerators.Free (fun i => T.second (U i)))

include t b d
theorem full :
    (balancedRestriction D T t).Full where
  map_surjective {F G} f := by
    have a := F.property.1
    have a' := G.property.1
    let u (i : I) : T.second (U i) ⋙ F.obj ⟶ T.second (U i) ⋙ G.obj :=
      Functor.whiskerLeft (Prod.sectR (U i) N) f.hom.hom
    obtain ⟨v,e⟩ := d.lift u
    refine ⟨ObjectProperty.homMk v, ObjectProperty.hom_ext _ ?_⟩
    have (n : N) : ((T.postcompose F.obj).first n).Additive :=
      (bilinear_post D T t F.obj F.property).1 n |>.1
    exact ext (B := T.postcompose F.obj) (H := T.postcompose G.obj) b e

omit b in
theorem faithful : (balancedRestriction D T t).Faithful where
  map_injective {F G} f g e := by
    have := F.property.1
    apply ObjectProperty.hom_ext
    apply d.ext
    intro i n
    exact NatTrans.congr_app (congrArg (fun z => z.hom.hom) e) (U i,n)

variable [∀ a : C, (MonoidalRightAction.actionRight M a).Additive] [HasFiniteBiproducts D]
theorem essSurj : (balancedRestriction D T t).EssSurj where
  mem_essImage B := by
    have (i : I) : (T.second (U i)).Additive := (t.2 _).1
    have (i : I) : (T.second (U i)).Linear k := (t.2 _).2
    have (i : I) : (B.obj.second (U i)).Additive := (B.property.2 _).1
    have (i : I) : (B.obj.second (U i)).Linear k := (B.property.2 _).2
    obtain ⟨F,p,q,w⟩ := d.extend k (fun i => B.obj.second (U i))
    have (n : N) : ((T.postcompose F).first n).Additive :=
      (bilinear_post D T t F ⟨p,q⟩).1 n |>.1
    have (n : N) : (B.obj.first n).Additive := (B.property.1 n).1
    exact ⟨⟨F,p,q⟩,⟨ObjectProperty.isoMk _ (iso (B := T.postcompose F) (H := B.obj)
      b (fun i => (w i).some))⟩⟩

theorem universal : (balancedRestriction D T t).IsEquivalence :=
  { full := full T t b d, faithful := faithful T t d, essSurj := essSurj T t b d }

end BalancedBifunctor.Free
end CatLib
