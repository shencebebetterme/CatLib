/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:53:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwistTranslation

/-! # A normalized associator twist respects the two charge comparisons -/
@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    {P : PicardMultiplication k G C} (a : P.CoherentReassociation)
    (b : P.CoherentReassociation)

local notation "A" => a.pieces
local notation "B" => b.pieces
local notation "U" => 𝟙_ (A)
local notation "W" => 𝟙_ (B)
local notation "J" => CoherentReassociation.marking a
local notation "K" => CoherentReassociation.marking b
variable (p : a.UnitsAgree b)
local notation "δ" => CoherentReassociation.unitChange a b
local notation "i" => CoherentReassociation.markChange a b

include p

theorem markChange_half (s : P.NeutralCharge) (T : C) (x : a.pieces) :
    ((a.half s T).β x).hom ≫ x ◁ (i).hom.app T =
      (i).hom.app T ▷ x ≫ ((b.half s T).β x).hom := by
  apply (cancel_epi (a.left T x).hom).mp
  erw [← Category.assoc,a.left_half,Category.assoc,a.right_markChange b p,
    ← Category.assoc (a.left T x).hom,a.left_markChange b p,b.left_half]

local notation "act" g:max => Functor.obj (BraidedAut.action D) (Discrete.mk g)

theorem markChange_passages {s : P.NeutralCharge} (t : s.Twist D)
    {g : G} {x : a.pieces} (h : x.degree = g) (T : C) :
    (a.passages t (m := x) h T).hom ≫ (i).hom.app ((act g).obj T) ▷ x =
      x ◁ (i).hom.app T ≫ (b.passages t (m := x) h T).hom := by
  subst g
  change (a.pass t x T).hom ≫ _ = _ ≫ (b.pass t x T).hom
  apply (cancel_epi ((a.left T x).hom ≫ ((a.half s T).β x).hom)).mp
  erw [Category.assoc,a.left_pass_assoc,a.left_markChange b p,Category.assoc,
    reassoc_of% a.markChange_half b p s T x,← Category.assoc (a.left T x).hom,
    a.left_markChange b p,b.left_pass]
  rfl

end CatLib.PicardMultiplication.CoherentReassociation
