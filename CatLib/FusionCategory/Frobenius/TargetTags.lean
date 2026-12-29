/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:13:47 +08:00
-/
module

public import CatLib.FusionCategory.ObjectPresentation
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

def join {X Y : C} (x : Option (P.Tag X)) (y : Option (P.Tag Y)) : Option (P.Tag (X ⊗ Y)) :=
  x.bind fun a => y.map (P.tensor a)

/-- A right dual retains the given mark when present. The chosen
section and all left duals are unmarked. -/
def presentation : ObjectPresentation k C where
  Label X := Option (P.Tag X)
  choose _ := none
  unit := some P.unit
  tensor := join P
  right x := x.map P.dual
  left _ := none

abbrev Obj := P.presentation.Obj
abbrev eval := P.presentation.eval
abbrev tag (X : C) (x : Option (P.Tag X)) : Obj P := P.presentation.tag X x
abbrev mark (x : Obj P) : Option (P.Tag ((eval P).obj x)) := P.presentation.label x
abbrev equivalence := P.presentation.equivalence

def Word (x : Obj P) : Prop := (mark P x).isSome

def get {X : Obj P} (h : Word P X) : P.Tag ((eval P).obj X) := (mark P X).get h

def bare (X : C) := tag P X none
def word {X : C} (x : P.Tag X) := tag P X (some x)

theorem eval_tensor {X Y U V : Obj P} (f : X ⟶ Y) (g : U ⟶ V) :
    (eval P).map (f ⊗ₘ g) = (eval P).map f ⊗ₘ (eval P).map g :=
  P.presentation.eval_tensor f g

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
