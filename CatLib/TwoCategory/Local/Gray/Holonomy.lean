/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:46 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Algebra
public import CatLib.TwoCategory.Local.Gray.Right

/-! # Holonomy on a right module

Décoppet–Xu, *Local Modules in Braided Monoidal 2-Categories*,
Definition 2.1.1 (https://arxiv.org/abs/2307.02843), equations (21)–(23).
With `1` and `2` denoting crossings on the first or last pair, the common
input in (21) has braid word `112112`. On one side we commute the last
pair and use Yang–Baxter on positions two to four. On the other side
we absorb `2112` by sliding the action, then remove the remaining double
crossing. Every term below is an invertible 2-cell in the given bicategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra.RightModule
open Crossing Crossing.Hexagons
variable {A X : B} {S : Algebra G A} {b : Braiding G} (M : S.RightModule X)

/-- A candidate holonomy compares the action after a double crossing
with the original action. -/
abbrev Loop (b : Braiding G) :=
  b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act ≅ M.act

namespace Loop

variable (k : S.Braided b) (h : M.Loop b)

/-- The second generator on triples parenthesized to the left. -/
abbrev second (b : Braiding G) (X Y Z : B) :=
  G.α X Y Z ≫ G.L X (b.braid.atPair Y Z) ≫ eqToHom (G.assoc_obj X Z Y).symm

local notation "p₁" => G.R (b.braid.atPair X A) A
local notation "q₁" => G.R (b.braid.atPair A X) A
local notation "s₂" => second b X A A
local notation "n₁" => G.R M.act A
local notation "m₂" => (G.α X A A ≫ G.L X S.mul)

set_option maxHeartbeats 1500000

/-- Normalize triple boundaries without modifying the crossing sequence. -/
local macro "triple " i:term:max : term =>
  `(rebase $i (by align_wires) (by align_wires)
    (by (try simp only [second, RightPasting.last, RightPasting.first, word121, word212,
       expandR, expandS, MonoidStructure.α, MonoidStructure.L_comp, MonoidStructure.R_comp,
       MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc]); align_wires)
    (by (try simp only [second, RightPasting.last, RightPasting.first, word121, word212,
       expandR, expandS, MonoidStructure.α, MonoidStructure.L_comp, MonoidStructure.R_comp,
       MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc]); align_wires))

/-- Remove a crossing of two algebra factors using the algebra braiding. -/
def commute : s₂ ≫ m₂ ≫ M.act ≅ m₂ ≫ M.act :=
  triple (whiskerRightIso (onL (G := G) X k.commute) M.act)

/-- Act twice with the algebra factors interchanged. -/
def swap : s₂ ≫ n₁ ≫ M.act ≅ n₁ ≫ M.act :=
  whiskerLeftIso _ M.assoc ≪≫ commute M k ≪≫ M.assoc.symm

/-- The first two strands undergo a complete turn before the action. -/
def first : p₁ ≫ q₁ ≫ n₁ ≫ M.act ≅ n₁ ≫ M.act :=
  triple (whiskerRightIso (onR (G := G) h A) M.act)

/-- Pass the product of two factors through a crossing and cancel the
crossing between the factors, the middle step of (21). -/
def productUnder :
    G.R (b.braid.atPair A A) X ≫ second b A A X ≫ q₁ ≫ m₂ ≫ M.act ≅
      G.R S.mul X ≫ b.braid.atPair A X ≫ M.act := by
  let i : second b A A X ≫ q₁ ≫ m₂ ≫ M.act ≅
      G.R S.mul X ≫ b.braid.atPair A X ≫ M.act :=
    triple (whiskerRightIso (b.hex.S A A X).symm (G.L X S.mul ≫ M.act) ≪≫
      rebracket (whiskerRightIso (b.braid.slide S.mul (𝟙 X)).symm M.act) :
        b.braid.expandS A A X ≫ G.L X S.mul ≫ M.act ≅
          G.R S.mul X ≫ b.braid.atPair A X ≫ M.act)
  exact whiskerLeftIso _ i ≪≫
    triple (whiskerRightIso (onR (G := G) k.commute X) (b.braid.atPair A X ≫ M.act))

/-- Absorb both crossings with the product in a single holonomy. -/
def productOver :
    p₁ ≫ second b A X A ≫ G.R S.mul X ≫ b.braid.atPair A X ≫ M.act ≅ m₂ ≫ M.act := by
  refine ?_ ≪≫ whiskerLeftIso m₂ h
  exact triple (whiskerRightIso (b.hex.R X A A).symm
    (G.R S.mul X ≫ b.braid.atPair A X ≫ M.act) ≪≫
    rebracket (whiskerRightIso (b.braid.slide (𝟙 X) S.mul).symm
      (b.braid.atPair A X ≫ M.act)) :
    b.braid.expandR X A A ≫ G.R S.mul X ≫ b.braid.atPair A X ≫ M.act ≅
      G.L X S.mul ≫ b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act)

/-- The braid move on the middle three crossings of (21). -/
def middle :
    q₁ ≫ s₂ ≫ p₁ ≫ q₁ ≫ m₂ ≫ M.act ≅
      second b A X A ≫ G.R (b.braid.atPair A A) X ≫ second b A A X ≫ q₁ ≫ m₂ ≫ M.act :=
  triple (whiskerRightIso (b.yangBaxter A X A) (q₁ ≫ m₂ ≫ M.act))

/-- Equation (21), the route using holonomy once at the product. -/
def tensorLeft : p₁ ≫ q₁ ≫ s₂ ≫ p₁ ≫ q₁ ≫ s₂ ≫ n₁ ≫ M.act ≅ m₂ ≫ M.act :=
  whiskerLeftIso p₁ (whiskerLeftIso q₁ (whiskerLeftIso s₂
    (whiskerLeftIso p₁ (whiskerLeftIso q₁ (whiskerLeftIso s₂ M.assoc ≪≫
      commute M k)))) ≪≫ middle M ≪≫ whiskerLeftIso (second b A X A) (productUnder M k)) ≪≫
    productOver M h

/-- Expand the two crossings after acting, sliding the action to the end.
The resulting four crossings have braid word `2112`. -/
def actionSlide :
    n₁ ≫ b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act ≅
      s₂ ≫ p₁ ≫ q₁ ≫ s₂ ≫ n₁ ≫ M.act := by
  let i := paste (b.braid.slide M.act (𝟙 A)) (b.braid.slide (𝟙 A) M.act)
  let j := whiskerRightIso (b.hex.S X A A) (b.braid.atPair A (G.obj X A)) ≪≫
    whiskerLeftIso (b.braid.expandS X A A) (b.hex.R A X A)
  exact triple (whiskerRightIso i M.act ≪≫ whiskerRightIso (whiskerRightIso j n₁) M.act)

/-- Equation (21), the route using two separate holonomies. -/
def tensorRight : p₁ ≫ q₁ ≫ s₂ ≫ p₁ ≫ q₁ ≫ s₂ ≫ n₁ ≫ M.act ≅ m₂ ≫ M.act :=
  whiskerLeftIso p₁ (whiskerLeftIso q₁ ((actionSlide (b := b) M).symm ≪≫ whiskerLeftIso n₁ h)) ≪≫
    first M h ≪≫ M.assoc

/-- Equation (22), slide the action first. -/
def actionLeft : n₁ ≫ b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act ≅ s₂ ≫ n₁ ≫ M.act :=
  actionSlide (b := b) M ≪≫ whiskerLeftIso s₂
    (whiskerLeftIso p₁ (whiskerLeftIso q₁ (swap M k)) ≪≫ first M h)

/-- Equation (22), remove the double crossing first. -/
def actionRight : n₁ ≫ b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act ≅ s₂ ≫ n₁ ≫ M.act :=
  whiskerLeftIso n₁ h ≪≫ (swap M k).symm

/-- Slide the unit around the double crossing, using normalization at the unit. -/
def unitSlide :
    Pasting.insertR G S.one X ≫ b.braid.atPair X A ≫ b.braid.atPair A X ≅
      Pasting.insertR G S.one X :=
  pre (eqToHom (G.right_obj X).symm)
    (paste (b.braid.slide (𝟙 X) S.one) (b.braid.slide S.one (𝟙 X))) (Category.assoc ..)
      (by change _ = _ ≫ (b.braid.atPair X G.unit ≫ b.braid.atPair G.unit X) ≫ G.L X S.one
          rw [k.norm.right, k.norm.left, eqToHom_trans, eqToHom_trans_assoc])

end Loop

/-- A local module structure on a specified right module. The three
coherence laws are equations (21), (22) and (23), respectively. -/
structure Holonomy (k : S.Braided b) where
  /-- Trivialization of double braiding followed by the action. -/
  hol : M.Loop b
  /-- Compatibility with multiplying two inputs. -/
  tensor : Loop.tensorLeft M k hol = Loop.tensorRight M hol
  /-- Compatibility with the right action. -/
  action : Loop.actionLeft M k hol = Loop.actionRight M k hol
  /-- Normalization at the unit. -/
  unit : whiskerLeftIso (Pasting.insertR G S.one X) hol ≪≫ M.right =
    whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (Loop.unitSlide (X := X) k) M.act ≪≫ M.right

end Algebra.RightModule
end CatLib.TwoCategory.Gray
