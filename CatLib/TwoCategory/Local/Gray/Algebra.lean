/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:38:13 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Basic
public import CatLib.TwoCategory.Gray.Algebra.Morphism

/-! # Braided algebras in a Gray monoid

Décoppet–Xu, *Local Modules in Braided Monoidal 2-Categories*,
Definition 1.5.1 (https://arxiv.org/abs/2307.02843). The crossing
of two factors followed by multiplication is identified with
multiplication by an invertible 2-cell. Its two hexagons and its
unit equation are equalities of pastings. The braiding is normalized
at the unit as in their semistrict convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra
variable {A : B} (S : Algebra G A) (b : Braiding G)

open Crossing Crossing.Hexagons

/-- Commute two inputs of the multiplication. -/
abbrev Commutor := b.braid.atPair A A ≫ S.mul ≅ S.mul

/-- Reassociate a structural pasting at a three-input boundary. -/
scoped macro "tighten " i:term:max : term =>
  `(rebase $i (by align_wires) (by align_wires)
    (by (try simp only [Pasting.first, Pasting.last, expandR, expandS,
       MonoidStructure.α, MonoidStructure.L_comp, MonoidStructure.R_comp,
       MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc]); align_wires)
    (by (try simp only [Pasting.first, Pasting.last, expandR, expandS,
       MonoidStructure.α, MonoidStructure.L_comp, MonoidStructure.R_comp,
       MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc]); align_wires))

namespace Commutor
variable (c : S.Commutor b)

set_option maxHeartbeats 800000

/-- Commute the first two of three inputs before multiplying all three. -/
def first : G.R (b.braid.atPair A A) A ≫ G.R S.mul A ≫ S.mul ≅ G.R S.mul A ≫ S.mul :=
  rebracket (whiskerRightIso (onR (G := G) c A) S.mul)

/-- Commute the last two of three inputs before multiplying all three. -/
def last : G.L A (b.braid.atPair A A) ≫ G.L A S.mul ≫ S.mul ≅ G.L A S.mul ≫ S.mul :=
  rebracket (whiskerRightIso (onL (G := G) A c) S.mul)

/-- Equation (16), expanding the crossing of a factor with a pair. -/
def expandR :
    b.braid.atPair A (G.obj A A) ≫ Pasting.last G S.mul ≫ S.mul ≅
      eqToHom (G.assoc_obj A A A).symm ≫ G.R S.mul A ≫ S.mul := by
  let i := whiskerLeftIso (G.R (b.braid.atPair A A) A) S.assoc.symm ≪≫ first S b c
  refine whiskerRightIso (b.hex.R A A A) _ ≪≫ ?_ ≪≫
    whiskerLeftIso (eqToHom (G.assoc_obj A A A).symm) i
  exact tighten (whiskerLeftIso (G.R (b.braid.atPair A A) A ≫ G.α A A A) (last S b c))

/-- Equation (16), moving the multiplication across the crossing. -/
def contractR :
    b.braid.atPair A (G.obj A A) ≫ Pasting.last G S.mul ≫ S.mul ≅
      eqToHom (G.assoc_obj A A A).symm ≫ G.R S.mul A ≫ S.mul := by
  refine whiskerLeftIso _ S.assoc.symm ≪≫ ?_ ≪≫ whiskerLeftIso (G.L A S.mul) c ≪≫ ?_
  · exact rebracket (whiskerRightIso (b.braid.slide (𝟙 A) S.mul).symm S.mul)
  · exact tighten S.assoc.symm

/-- Equation (17), commuting twice before multiplication. -/
def expandS :
    b.braid.expandS A A A ≫ G.L A S.mul ≫ S.mul ≅ Pasting.last G S.mul ≫ S.mul := by
  let i := whiskerLeftIso (G.R (b.braid.atPair A A) A) S.assoc.symm ≪≫
    first S b c ≪≫ S.assoc
  refine ?_ ≪≫ pre (G.α A A A) (last S b c) rfl (Category.assoc ..)
  exact tighten (whiskerLeftIso (G.α A A A ≫ G.L A (b.braid.atPair A A) ≫
    eqToHom (G.assoc_obj A A A).symm) i)

/-- Equation (17), assembling the pair into a single crossing. -/
def contractS :
    b.braid.expandS A A A ≫ G.L A S.mul ≫ S.mul ≅ Pasting.last G S.mul ≫ S.mul :=
  whiskerRightIso (b.hex.S A A A).symm _ ≪≫
    rebracket (whiskerRightIso (b.braid.slide S.mul (𝟙 A)).symm S.mul) ≪≫
    whiskerLeftIso (G.R S.mul A) c ≪≫ S.assoc

/-- Move the inserted unit through the crossing. -/
def slideUnit (n : b.UnitNormalized) :
    Pasting.insertR G S.one A ≫ b.braid.atPair A A ≅ Pasting.insertL G S.one A :=
  pre (eqToHom (G.right_obj A).symm) (b.braid.slide (𝟙 A) S.one)
    (Category.assoc ..)
    (by change _ = _ ≫ b.braid.atPair A G.unit ≫ G.R S.one A
        rw [n.right, eqToHom_trans_assoc])

end Commutor

/-- A braided pseudomonoid with both hexagons and unit coherence. -/
structure Braided where
  /-- Normalization convention on the ambient braiding. -/
  norm : b.UnitNormalized
  /-- The algebra braiding. -/
  commute : S.Commutor b
  /-- Crossing a factor over a product, equation (16). -/
  over : Commutor.expandR S b commute = Commutor.contractR S b commute
  /-- Crossing a pair over a factor, equation (17). -/
  under : Commutor.expandS S b commute = Commutor.contractS S b commute
  /-- Inserting the unit, equation (18). -/
  unit : whiskerLeftIso (Pasting.insertR G S.one A) commute ≪≫ S.right =
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Commutor.slideUnit S b norm) S.mul ≪≫ S.left

end Algebra
end CatLib.TwoCategory.Gray
