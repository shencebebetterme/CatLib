/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:44:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorUnitors
public import CatLib.FusionCategory.Frobenius.PresentedCoherence
public import CatLib.FusionCategory.Frobenius.MarkedRows
public import CatLib.FusionCategory.Frobenius.WordBall

/-! # The graded exterior source with integral associators and unit constraints -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree FusionTree.Exterior
open scoped NNReal Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ) [BraidedCategory P.Space] {cup cap : I → ℂˣ}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ P.line d}
    {p : PivotalStructure P.Space} {δ : ℂ} {w : AbsoluteValue ℂ ℝ≥0}
    (h : WordLattice p δ (BraidCoordinates.moves P cup cap) w l)

def unitLine : (leaf N.unit).obj P.line ≅ 𝟙_ P.Space := Iso.refl _

include h in
theorem associators : SumFrame.Associators P.line l w :=
  ⟨fun i j k => h.fixed (.assoc i j k),fun i j k => h.fixed (.assocInv i j k)⟩

include h in
theorem unitors : SumFrame.Unitors (leaf N.unit) (unitLine P) l w where
  left i := by
    simp only [unitLine,Iso.refl_hom,id_whiskerRight,Category.id_comp]
    exact h.fixed (.left i)
  leftInv i := by
    simp only [unitLine,Iso.refl_inv]
    erw [id_whiskerRight,Category.comp_id]
    exact h.fixed (.leftInv i)
  right i := by
    simp only [unitLine,Iso.refl_hom,whiskerLeft_id,Category.id_comp]
    exact h.fixed (.right i)
  rightInv i := by
    simp only [unitLine,Iso.refl_inv]
    erw [whiskerLeft_id,Category.comp_id]
    exact h.fixed (.rightInv i)

variable {R : Type 1} [Category.{0} R] [FusionCategory ℂ R] [Fintype (SimpleClass R)]
    (S : DeligneTensorProduct.{0,1} ℂ P.Space P.Spaceᴹᵒᵖ R) [S.tensor.obj.Monoidal]

def prepared : Presentations ℂ (line S P.line) :=
  (presentations S P.line (labels P).surjective).withUnit (unitIso S (unitLine P))

theorem coherent (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1) :
    SourceMark.Coherent (CentralLift.norm S (prepared P S) hp hw hz hd h) :=
  Presentations.coherent _ (unitIso S (unitLine P)) hw (pow_ne_zero 2 hz)
    (by rw [map_pow,sq]; exact mul_le_one' hd hd) (Exterior.word_lattice S hp hw h)
    (Exterior.associators S (associators P h)) (Exterior.unitors S _ (unitors P h))

end CatLib.Frobenius.BraidCoordinates
