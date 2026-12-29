/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:49:59 +08:00
-/
module

public import CatLib.FusionCategory.Morita.EnvelopingRestriction
public import CatLib.FusionCategory.Morita.BimoduleCentralComparison

/-! # Identifications of central translations on a bimodule

The unit sections of a monoidal presentation identify each of the two
central translations with the corresponding translation for the action
of the enveloping category, respecting both module structures.
-/

@[expose] public section
noncomputable section
namespace CatLib.EnvelopingAction
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open RelativeHalfBraiding TensorCategory DualModuleCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe v u
variable {k : Type*} [Field k] {C D : Type*} {E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (T : DeligneTensorProduct.{v,u} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]

variable (M : FiniteSemisimpleBimoduleCategory.{u,v} k C D)
    [MonoidalLeftAction E M.carrier] [LinearModuleCategory E M.carrier k]
    (q : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M.carrier)
      (T.tensor.obj ⋙ curriedActionMop E M.carrier))
local notation "P" => M.carrier
local notation "J" => T.tensor.obj
local notation "K" => T.dualToBimodule q
local notation "ctr" => T.centerExterior ⋙ centerAction E (P) k
local notation "B" => (BimoduleFunctor C D (P) (P))ᴹᵒᵖ
local notation "A" => J ⋙ curriedActionMop E (P)
local notation "I₁" => (𝟙_ (Center C))
local notation "I₂" => (𝟙_ (Center Dᴹᵒᵖ))
local notation "L" => Prod.sectL (Center C) I₂
local notation "R" => Prod.sectR I₁ (Center Dᴹᵒᵖ)
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule
  FiniteSemisimpleBimoduleCategory.rightAdd actionLeft_preservesFiniteColimits

theorem inv_comm {H : Type*} [Category* H] [MonoidalCategory H]
    {X Y S : H} {f : X ⟶ Y} {a : X ⊗ S ≅ S ⊗ X} {b : Y ⊗ S ≅ S ⊗ Y}
    (h : f ▷ S ≫ b.hom = a.hom ≫ S ◁ f) :
    a.inv ≫ f ▷ S = S ◁ f ≫ b.inv := by
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ← assoc, ← h, assoc, Iso.hom_inv_id, comp_id]

/-- Comparison of left translation by a central object with its extension. -/
def leftObj (Z : Center C) :
    (M.centerLeft.obj Z).1 ≅ (K).obj ((ctr).obj (Z,I₂)).1 := by
  refine (BimoduleFunctor.isoMk (F := (M.centerLeft.obj Z).1.unmop)
    (G := ((K).obj ((ctr).obj (Z,I₂)).1).unmop)
    (q.leftIso.app Z.1).unmop ?_ ?_).mop
  · intro X m
    let b := ((T.restrictDual (P)).obj ((ctr).obj (Z,I₂)).1).2
    have h := CrossingSquare.pull_test (e := q.leftIso.app X) (f := q.leftIso.hom.app Z.1)
      (a := mapCrossing (curriedActionMop C (P)) (Z.2.β X)) (q.left_square b X) (by
        unfold b
        rw [exterior_crossing]
        exact q.left_left Z X)
    exact congrArg (fun g => g.unmop.app m) (inv_comm h)
  · intro Y m
    let b := ((T.restrictDual (P)).obj ((ctr).obj (Z,I₂)).1).2
    have h := CrossingSquare.pull_test (e := q.rightIso.app Y) (f := q.leftIso.hom.app Z.1)
      (a := (BimoduleCategory.pairInterchange C D (P)).swap Z.1 Y) (q.right_square b Y) (by
        unfold b
        rw [exterior_crossing]
        exact q.left_right Z Y)
    exact congrArg (fun g => g.unmop.app m) (inv_comm h)

/-- Comparison of right translation by a central object with its extension. -/
def rightObj (Z : Center Dᴹᵒᵖ) :
    (M.centerRightMop.obj Z).1 ≅ (K).obj ((ctr).obj (I₁,Z)).1 := by
  refine (BimoduleFunctor.isoMk (F := (M.centerRightMop.obj Z).1.unmop)
    (G := ((K).obj ((ctr).obj (I₁,Z)).1).unmop)
    (q.rightIso.app Z.1).unmop ?_ ?_).mop
  · intro X m
    let b := ((T.restrictDual (P)).obj ((ctr).obj (I₁,Z)).1).2
    have h := CrossingSquare.pull_test (e := q.leftIso.app X) (f := q.rightIso.hom.app Z.1)
      (a := ((BimoduleCategory.pairInterchange C D (P)).swap X Z.1).symm) (q.left_square b X) (by
        unfold b
        rw [exterior_crossing]
        exact q.right_left Z X)
    exact congrArg (fun g => g.unmop.app m) (inv_comm h)
  · intro Y m
    let b := ((T.restrictDual (P)).obj ((ctr).obj (I₁,Z)).1).2
    have h := CrossingSquare.pull_test (e := q.rightIso.app Y) (f := q.rightIso.hom.app Z.1)
      (a := mapCrossing (curriedActionMop Dᴹᵒᵖ (P)) (Z.2.β Y)) (q.right_square b Y) (by
        unfold b
        rw [exterior_crossing]
        exact q.right_right Z Y)
    exact congrArg (fun g => g.unmop.app m) (inv_comm h)


/-- Comparison of the underlying left central functors. -/
def leftUnderlying :
    M.centerLeft ⋙ Center.forget (B) ≅ (L ⋙ (ctr)) ⋙ Center.forget _ ⋙ (K) :=
  NatIso.ofComponents (leftObj T M q) (by
    intro Z W f
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    exact congrArg (fun g => g.unmop.app m) (q.leftIso.hom.naturality f.f))

/-- Comparison of the underlying right central functors. -/
def rightUnderlying :
    M.centerRightMop ⋙ Center.forget (B) ≅ (R ⋙ (ctr)) ⋙ Center.forget _ ⋙ (K) :=
  NatIso.ofComponents (rightObj T M q) (by
    intro Z W f
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    exact congrArg (fun g => g.unmop.app m) (q.rightIso.hom.naturality f.f))

end CatLib.EnvelopingAction
