/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:07:06 +08:00
-/
module

public import CatLib.FusionCategory.BraidedInclusion
public import CatLib.FusionCategory.SuperWitt.Simple.Piece

/-! # Relative products over sVec without nontrivial Tannakian subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}

omit [Fintype (SimpleClass X.C)] in
theorem center_complement (h : E ≤ S) (T : Sub) : E ≤ S ⊓ T.centralizer :=
  le_inf h (centralizer_antitone le_top)

def split (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) (ht : E ≤ T) (l : T ≤ S) :
    Product (piece X T ht nt)
      (piece X (S ⊓ T.centralizer) (center_complement X (ht.trans l) T) nt)
      (piece X S (ht.trans l) nt) := by
  refine { left := braidedInclusion l
           right := braidedInclusion inf_le_left
           centralizer := braidedInclusion_centralizer l
           base_transparent := ?_ }
  intro V W
  exact (centralizes_map_iff S.property.ι _ _).mp
    ((X.base.transparent _).mp (X.base.F.obj_mem_essImage V) W.obj)

/-- Computing the class in the ambient group avoids changing the lattice
of subcategories at each stage of the relative decomposition. -/
def pieceClass (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) (S : Sub) : SuperWittGroup ℂ :=
  if h : E ≤ S then classOf (piece X S h nt) else 0

theorem pieceClass_eq (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) (h : E ≤ S) :
    pieceClass X nt S = classOf (piece X S h nt) := dite_eq_left h

variable (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C)

theorem pieceClass_add (ht : E ≤ T) (l : T ≤ S) :
    pieceClass X nt T + pieceClass X nt (S ⊓ T.centralizer) = pieceClass X nt S := by
  rw [pieceClass_eq X nt ht,pieceClass_eq X nt (center_complement X (ht.trans l) T),
    pieceClass_eq X nt (ht.trans l)]
  exact (split X nt ht l).add

theorem pieceClass_center : pieceClass X nt (E) = 0 := by
  have h := pieceClass_add X nt (le_refl (E)) (le_refl (E))
  rw [meet X le_rfl nt] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem pieceClass_top : pieceClass X nt ⊤ = classOf X := by
  rw [pieceClass_eq X nt le_top]
  exact of_equivalence (topBraidedEquivalence ℂ X.C)

end CatLib.SuperWitt
