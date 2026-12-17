/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:57:40 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Slides

/-! # Module map coherence as commuting squares

The structure equations for a module map can be written with either
the source or the target as the distinguished boundary. We rotate
them into a form that stacks under composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Square

theorem rotate {C : Type*} [Category* C] {A D E F H K : C}
    (u : A ≅ D) (v : E ≅ F) (a : D ≅ F) (b : A ≅ E) (s : H ≅ D) (t : E ≅ K) :
    s ≪≫ a ≪≫ v.symm ≪≫ t = s ≪≫ u.symm ≪≫ b ≪≫ t ↔ u ≪≫ a = b ≪≫ v := by
  rw [Iso.ext_iff, Iso.ext_iff]
  simp only [Iso.trans_hom, Iso.symm_hom, cancel_epi]
  simp only [← Category.assoc, cancel_mono]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]

end Square

namespace Algebra.RightModule
open RightPasting Square Crossing
variable {A X Y : B} {S : Algebra G A} (M : S.RightModule X) (N : S.RightModule Y)
    {f : X ⟶ Y} (a : G.R f A ≫ N.act ≅ M.act ≫ f)

/-- Slide past two successive actions. -/
def two : G.R (G.R f A) A ≫ first G N.act ≫ N.act ≅ (first G M.act ≫ M.act) ≫ f :=
  paste (push (G.tensoringRight A).toPseudofunctor a) a

/-- Slide past multiplication and the action. -/
def product : G.R (G.R f A) A ≫ last G S.mul Y ≫ N.act ≅ (last G S.mul X ≫ M.act) ≫ f :=
  paste (acrossLast S f).symm a

/-- Slide past insertion of a unit and the action. -/
def insert : f ≫ Pasting.insertR G S.one Y ≫ N.act ≅ (Pasting.insertR G S.one X ≫ M.act) ≫ f :=
  paste (Pasting.acrossRight G S.id.one f).symm a

/-- The square on the two identity 1-cells. -/
def trivial (f : X ⟶ Y) : f ≫ 𝟙 Y ≅ 𝟙 X ≫ f := ρ_ _ ≪≫ (λ_ _).symm

theorem sourceAssoc_eq :
    sourceAssoc (S := S) a.symm M.assoc =
      (α_ _ _ _).symm ≪≫ whiskerRightIso M.assoc f ≪≫ (product M N a).symm ≪≫ Iso.refl _ := by
  apply Iso.ext
  simp only [sourceAssoc, product, paste, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Category.comp_id,
    post, Strict.associator_eqToIso, Category.assoc]
  rfl

theorem targetAssoc_eq :
    targetAssoc (S := S) a.symm N.assoc =
      (α_ _ _ _).symm ≪≫ (two M N a).symm ≪≫
        whiskerLeftIso (G.R (G.R f A) A) N.assoc ≪≫ Iso.refl _ := by
  unfold two targetAssoc
  rw [← slot₁_push]
  apply Iso.ext
  simp only [paste, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Category.comp_id,
    post, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [Strict.associator_eqToIso]
  rfl

/-- Associativity compatibility is a square with horizontal edges the
source and target action associators. -/
theorem assoc_iff :
    sourceAssoc (S := S) a.symm M.assoc = targetAssoc (S := S) a.symm N.assoc ↔
      two M N a ≪≫ whiskerRightIso M.assoc f =
        whiskerLeftIso (G.R (G.R f A) A) N.assoc ≪≫ product M N a := by
  rw [sourceAssoc_eq, targetAssoc_eq, rotate]

theorem sourceUnit_eq (f : X ⟶ Y) :
    Pasting.sourceUnit M.right f =
      (α_ _ _ _).symm ≪≫ whiskerRightIso M.right f ≪≫ (trivial f).symm ≪≫ ρ_ f := by
  apply Iso.ext
  simp only [trivial, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Pasting.sourceUnit, post, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso]
  rfl

theorem targetUnit_eq :
    targetUnit (S := S) a.symm N.right =
      (α_ _ _ _).symm ≪≫ (insert M N a).symm ≪≫ whiskerLeftIso f N.right ≪≫ ρ_ f := by
  apply Iso.ext
  simp only [targetUnit, insert, paste, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, pre, post, Category.assoc, Iso.inv_hom_id_assoc,
    eqToIso_refl, Iso.refl_hom, Category.id_comp]
  simp only [Strict.associator_eqToIso, Strict.rightUnitor_eqToIso]
  rfl

/-- Unitor compatibility is a square with horizontal edges the
source and target right unitors. -/
theorem unit_iff :
    Pasting.sourceUnit M.right f = targetUnit (S := S) a.symm N.right ↔
      insert M N a ≪≫ whiskerRightIso M.right f = whiskerLeftIso f N.right ≪≫ trivial f := by
  rw [sourceUnit_eq, targetUnit_eq M N a, rotate]

end Algebra.RightModule
end CatLib.TwoCategory.Gray
