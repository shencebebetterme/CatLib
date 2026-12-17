/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:13:47 +08:00
-/
module

public import CatLib.FusionCategory.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Transport
public import CatLib.FusionCategory.Frobenius.WordSums

/-! # A target category retaining the presentation of each word

An object may have many lifts through the central functor. Each mark
specifies one presentation. An unmarked copy of every object keeps
the evaluation essentially surjective, including at non-word simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type 1} [Category.{0} C] {k : Type} [Field k] [FusionCategory k C]

structure TargetTags (k : Type) [Field k] (C : Type 1) [Category.{0} C] [FusionCategory k C] where
  Tag : C → Type 1
  unit : Tag (𝟙_ C)
  tensor : ∀ {X Y}, Tag X → Tag Y → Tag (X ⊗ Y)
  dual : ∀ {X}, Tag X → Tag (Xᘁ : C)

namespace TargetTags
variable (P : TargetTags k C)

def forget (x : Σ X, Option (P.Tag X)) : C := x.1

abbrev Obj := InducedCategory C (forget P)
abbrev eval : Obj P ⥤ C := inducedFunctor (forget P)

def tag (X : C) (x : Option (P.Tag X)) : Obj P := Sigma.mk X x

def mark (x : Obj P) : Option (P.Tag ((eval P).obj x)) :=
  (show Σ X, Option (P.Tag X) from x).2

def Word (x : Obj P) : Prop := (mark P x).isSome

def get {X : Obj P} (h : Word P X) : P.Tag ((eval P).obj X) := (mark P X).get h

def bare (X : C) := tag P X none
def word {X : C} (x : P.Tag X) := tag P X (some x)

instance essSurj : (eval P).EssSurj where
  mem_essImage X := ⟨bare P X,⟨Iso.refl X⟩⟩

def join {X Y : C} (x : Option (P.Tag X)) (y : Option (P.Tag Y)) : Option (P.Tag (X ⊗ Y)) :=
  x.bind fun a => y.map (P.tensor a)

instance tensorStruct : MonoidalCategoryStruct (Obj P) where
  tensorObj x y := tag P _ (join P (mark P x) (mark P y))
  tensorUnit := word P P.unit
  whiskerLeft x _ _ f := InducedCategory.homMk ((eval P).obj x ◁ f.hom)
  whiskerRight f y := InducedCategory.homMk (f.hom ▷ (eval P).obj y)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  associator x y z := InducedCategory.isoMk (α_ ((eval P).obj x) ((eval P).obj y) ((eval P).obj z))
  leftUnitor x := InducedCategory.isoMk (λ_ ((eval P).obj x))
  rightUnitor x := InducedCategory.isoMk (ρ_ ((eval P).obj x))

def strictData : Monoidal.InducingFunctorData (eval P) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; simp; erw [Category.id_comp]; rfl
  whiskerRight_eq := by intros; simp; erw [Category.id_comp]; rfl
  tensorHom_eq := by intros; simp; erw [Category.id_comp]; rfl
  associator_eq := by intros; simp; erw [Category.id_comp,id_whiskerRight,Category.id_comp]; rfl
  leftUnitor_eq := by intros; simp; erw [Category.id_comp,id_whiskerRight,Category.id_comp]; rfl
  rightUnitor_eq := by intros; simp; erw [Category.id_comp,whiskerLeft_id,Category.id_comp]; rfl

instance monoidal : MonoidalCategory (Obj P) := Monoidal.induced (eval P) (strictData P)

instance strict : (eval P).Monoidal := Monoidal.fromInducedMonoidal _ (strictData P)

instance isEquivalence : (eval P).IsEquivalence := {}

abbrev equivalence : Obj P ≌ C := (eval P).asEquivalence

theorem eval_tensor {X Y U V : Obj P} (f : X ⟶ Y) (g : U ⟶ V) :
    (eval P).map (f ⊗ₘ g) = (eval P).map f ⊗ₘ (eval P).map g := rfl


theorem word_mem {X : C} (x : P.Tag X) : Word P (word P x) := rfl

theorem recover {X : Obj P} (h : Word P X) : word P (get P h) = X := by
  unfold word tag get
  rw [Option.some_get]
  rfl

theorem unit_mem : Word P (𝟙_ (Obj P)) := rfl

theorem tensor_mem {X Y : Obj P} (x : Word P X) (y : Word P Y) :
    Word P (X ⊗ Y) := by
  rw [← recover P x,← recover P y]
  exact word_mem P (P.tensor (get P x) (get P y))

end TargetTags
end CatLib.Frobenius
