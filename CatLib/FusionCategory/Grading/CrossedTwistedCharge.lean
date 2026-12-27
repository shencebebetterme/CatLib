/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:41:10 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedCharge

/-! # Restriction of twisted neutral charges

Removing the ordinary half-braiding from the charge comparison gives
the crossing with a homogeneous source. The left action equation becomes
right linearity, and the tensor equation is the first crossed hexagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory MonoidalLeftAction CategoricalGroupAction
open Functor.LaxMonoidal
open scoped MonoidalLeftAction Classical
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {D : Type (u+1)} [Category.{u} D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ)
local notation "C" => γ.Component 1
variable {g : G} {A : γ.Component 1 ⥤ γ.Component 1} [A.Monoidal]
    (t : letI := B.neutralBraided
         TwistedCharge A (γ.Component g))
    {m n : D}
local notation "i" X:max m:max => B.neutralIso (ObjectProperty.FullSubcategory.property X) m

/-- Pass an object of degree `g` across the neutral object. -/
def pass (hm : γ.component k D g m) (X : C) : m ⊗ X.obj ≅ (A.obj X).obj ⊗ m :=
  letI := B.neutralBraided
  (i X m).symm ≪≫ (γ.component k D g).ι.mapIso (t.iso X ⟨m,hm⟩)

@[reassoc] theorem pass_spec (hm : γ.component k D g m) (X : C) :
    letI := B.neutralBraided
    (i X m).hom ≫ (B.pass t hm X).hom = (t.iso X ⟨m,hm⟩).hom.hom := by
  let := B.neutralBraided
  unfold pass
  rw [Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
  rfl

theorem pass_natural (hm : γ.component k D g m) (hn : γ.component k D g n) (f : m ⟶ n)
    (X : C) : f ▷ X.obj ≫ (B.pass t hn X).hom = (B.pass t hm X).hom ≫ (A.obj X).obj ◁ f := by
  let := B.neutralBraided
  apply (cancel_epi (i X m).hom).mp
  rw [← B.neutralIso_right_assoc,pass_spec,pass_spec_assoc]
  exact congrArg (γ.component k D g).ι.map
    (t.naturality X (m := ⟨m,hm⟩) (n := ⟨n,hn⟩) ((γ.component k D g).homMk f))

theorem pass_charge (hm : γ.component k D g m) {X Y : C} (f : X ⟶ Y) :
    m ◁ f.hom ≫ (B.pass t hm Y).hom = (B.pass t hm X).hom ≫ (A.map f).hom ▷ m := by
  let := B.neutralBraided
  apply (cancel_epi (i X m).hom).mp
  rw [← B.neutralIso_left_assoc _ Y.property,pass_spec,pass_spec_assoc]
  exact congrArg (γ.component k D g).ι.map (t.charge f ⟨m,hm⟩)

theorem pass_left (hm : γ.component k D g m) (Y X : C)
    (h : γ.component k D g (Y.obj ⊗ m)) :
    (α_ Y.obj m X.obj).hom ≫ Y.obj ◁ (B.pass t hm X).hom ≫ (α_ Y.obj (A.obj X).obj m).inv ≫
      (i Y (A.obj X).obj).hom ▷ m =
    (B.pass t h X).hom ≫ (α_ (A.obj X).obj Y.obj m).inv := by
  let := B.neutralBraided
  apply (cancel_epi (i X (Y.obj ⊗ m)).hom).mp
  apply (cancel_mono (α_ (A.obj X).obj Y.obj m).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,pass_spec]
  have a := (B.neutralHalf X).monoidal Y.obj m
  change (i X (Y.obj ⊗ m)).hom = _ at a
  rw [a]
  change ((α_ X.obj Y.obj m).inv ≫ (i X Y.obj).hom ▷ m ≫ (α_ Y.obj X.obj m).hom ≫
    Y.obj ◁ (i X m).hom ≫ (α_ Y.obj m X.obj).inv) ≫ _ = _
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc,pass_spec,← Category.assoc _ (α_ Y.obj X.obj m).hom,
    ← Category.assoc]
  exact (congrArg (γ.component k D g).ι.map (t.action X Y ⟨m,hm⟩)).symm

theorem pass_right (hm : γ.component k D g m) (hn : γ.component k D 1 n)
    (p : γ.component k D g (m ⊗ n)) (X : C) :
    m ◁ (B.neutralIso hn X.obj).hom ≫ (α_ m X.obj n).inv ≫ (B.pass t hm X).hom ▷ n ≫
      (α_ (A.obj X).obj m n).hom = (α_ m n X.obj).inv ≫ (B.pass t p X).hom := by
  let Y : C := ⟨n,hn⟩
  have h : γ.component k D g (n ⊗ m) := by simpa using γ.tensor_support hn hm
  have a := (B.neutralHalf Y).right_of_left (Iso.refl (n ⊗ m)) (Iso.refl n)
    (B.pass t hm X).hom (B.pass t h X).hom (B.pass t p X).hom
    (by simp only [Iso.refl_hom,id_whiskerRight,whiskerLeft_id,Category.id_comp]
        exact B.pass_left t hm Y X h)
    (B.pass_natural t h p _ X)
  erw [Iso.refl_hom,Iso.refl_inv,id_whiskerRight,whiskerLeft_id,
    Category.id_comp,Category.comp_id] at a
  exact a.symm

theorem pass_tensor (hm : γ.component k D g m) (X Y : C) :
    (α_ m X.obj Y.obj).hom ≫ (B.pass t hm (X ⊗ Y)).hom =
      (B.pass t hm X).hom ▷ Y.obj ≫ (α_ (A.obj X).obj m Y.obj).hom ≫
        (A.obj X).obj ◁ (B.pass t hm Y).hom ≫
        (α_ (A.obj X).obj (A.obj Y).obj m).inv ≫ (μ A X Y).hom ▷ m := by
  let := B.neutralBraided
  refine tensor_of_charge (B.neutralHalf Y) (i X m) (i (X ⊗ Y) m) _ _ _ _
    (B.neutral_tensor_charge X Y m) ?_
  change (i (X ⊗ Y) m).hom ≫ _ = _ ≫ _ ≫ Y.obj ◁ ((i X m).hom ≫ _) ≫ _ ≫
    (A.obj X).obj ◁ ((i Y m).hom ≫ _) ≫ _
  rw [pass_spec,pass_spec,pass_spec]
  exact congrArg (γ.component k D g).ι.map (t.tensor X Y ⟨m,hm⟩)

end CatLib.CrossedBraiding
