/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:06:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleEndofunctor
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Endofunctors act on bimodule functor categories

Postcomposition is monoidal in diagrammatic order, and precomposition
is monoidal with the opposite order. All structure maps are the
associators and unitors of composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] endofunctorMonoidalCategory
variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]
local notation "E" A:max => BimoduleFunctor C D A A
local notation "H" => BimoduleFunctor C D M N
local notation "J" => BimoduleFunctor C D M N ⥤ BimoduleFunctor C D M N

variable (M) in
/-- Postcomposition on the target. -/
def post : E N ⥤ J where
  obj G := postcompose G
  map f := {
    app F := whiskerLeft F f
    naturality _ _ t := Hom.ext (NatTrans.ext
      (funext fun m => f.hom.naturality (t.hom.app m))) }
  map_id _ := NatTrans.ext (funext fun _ => Hom.ext rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => Hom.ext rfl)

variable (N) in
/-- Precomposition on the source. -/
def pre : E M ⥤ (J)ᴹᵒᵖ where
  obj F := mop (precompose F)
  map f := .mop {
    app G := whiskerRight f G
    naturality _ _ t := Hom.ext (NatTrans.ext
      (funext fun m => (t.hom.naturality (f.hom.app m)).symm)) }
  map_id _ := congrArg Quiver.Hom.mop (NatTrans.ext
    (funext fun F => Hom.ext (Functor.whiskerRight_id F.toFunctor)))
  map_comp f g := congrArg Quiver.Hom.mop (NatTrans.ext
    (funext fun F => Hom.ext (Functor.whiskerRight_comp f.hom g.hom F.toFunctor)))


def postTensor (F G : E N) :
    (post M).obj F ⊗ (post M).obj G ≅ (post M).obj (F ⊗ G) :=
  NatIso.ofComponents (fun A => associator A F G) (by
    intro X Y f
    apply Hom.ext
    ext m
    change G.toFunctor.map (F.toFunctor.map (f.hom.app m)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl)

def postUnit : 𝟙_ (J) ≅ (post M).obj (𝟙_ (E N)) :=
  NatIso.ofComponents (fun A => (rightUnitor A).symm) (by
    intro X Y f
    apply Hom.ext
    ext m
    change f.hom.app m ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl)

def preTensor (F G : E M) :
    (pre N).obj F ⊗ (pre N).obj G ≅ (pre N).obj (F ⊗ G) :=
  (NatIso.ofComponents (F := ((pre N).obj G).unmop ⋙ ((pre N).obj F).unmop)
    (G := ((pre N).obj (F ⊗ G)).unmop) (fun A => (associator F G A).symm) (by
    intro X Y f
    apply Hom.ext
    ext m
    change f.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl)).mop

def preUnit : 𝟙_ (J)ᴹᵒᵖ ≅ (pre N).obj (𝟙_ (E M)) :=
  (NatIso.ofComponents (F := 𝟭 H) (G := ((pre N).obj (𝟙_ (E M))).unmop)
    (fun A => (leftUnitor A).symm) (by
    intro X Y f
    apply Hom.ext
    ext m
    change f.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl)).mop

instance postMonoidal : (post (C := C) (D := D) (N := N) M).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := postUnit
    μIso := postTensor
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    ext A
    apply Hom.ext
    ext m
    change Z.toFunctor.map (f.hom.app (A.toFunctor.obj m)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z f
    ext A
    apply Hom.ext
    ext m
    change f.hom.app (Z.toFunctor.obj (A.toFunctor.obj m)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z
    ext A
    apply Hom.ext
    ext m
    change Z.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    erw [Z.toFunctor.map_id]
  · intro X
    ext A
    apply Hom.ext
    ext m
    change 𝟙 _ = X.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    erw [X.toFunctor.map_id, Category.id_comp, Category.id_comp]
  · intro X
    ext A
    apply Hom.ext
    ext m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    erw [Category.id_comp, Category.id_comp]

theorem pre_ext {F G : (J)ᴹᵒᵖ} {a b : F ⟶ G}
    (q : ∀ (A : H) (m : M), (a.unmop.app A).hom.app m = (b.unmop.app A).hom.app m) : a = b :=
  congrArg Quiver.Hom.mop (NatTrans.ext (funext fun A => Hom.ext (NatTrans.ext (funext (q A)))))

instance preMonoidal : (pre (C := C) (D := D) (M := M) N).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := preUnit
    μIso := preTensor
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    apply pre_ext
    intro A m
    change A.toFunctor.map (Z.toFunctor.map (f.hom.app m)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z f
    apply pre_ext
    intro A m
    change A.toFunctor.map (f.hom.app (Z.toFunctor.obj m)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z
    apply pre_ext
    intro A m
    change 𝟙 _ ≫ 𝟙 _ ≫ A.toFunctor.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    erw [A.toFunctor.map_id]
  · intro X
    apply pre_ext
    intro A m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ A.toFunctor.map (𝟙 _)
    erw [A.toFunctor.map_id, Category.id_comp, Category.id_comp]
  · intro X
    apply pre_ext
    intro A m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ A.toFunctor.map (𝟙 _)
    erw [A.toFunctor.map_id, Category.id_comp, Category.id_comp]

end CatLib.BimoduleFunctor
