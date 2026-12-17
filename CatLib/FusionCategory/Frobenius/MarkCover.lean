/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:08:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkBlocks
public import CatLib.FusionCategory.Frobenius.PresentedMoves
public import CatLib.FusionCategory.Frobenius.SourceFrames

/-! # Integral inclusions and projections for presentations by simple sums -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    {q : PivotalStructure D} {w : AbsoluteValue ℂ ℝ≥0}

variable {I J : Type}

def BlockFrame.relabel {L : I → E} {M : J → E} {X : E} (x : BlockFrame L X)
    (s : I → J) (u : ∀ i, M (s i) ≅ L i) : BlockFrame M X where
  size := x.size
  label i := s (x.label i)
  ι i := (u (x.label i)).hom ≫ x.ι i
  π i := x.π i ≫ (u (x.label i)).inv
  diag i := by
    rw [Category.assoc,← Category.assoc (x.ι i),x.diag,Category.id_comp,Iso.hom_inv_id]
  off i j h := by
    rw [Category.assoc,← Category.assoc (x.ι i),x.off i j h,zero_comp,comp_zero]
  total := by
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    exact x.total

namespace FusionTree
variable {L : I → D} (P : Presentations ℂ L)
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice ℂ L d}
    {p : PivotalStructure D} {δ : ℂ} {ar : J → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    (hw : IsNonarchimedean w) (hδ : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w a)

theorem Presentations.unitSums : (P.sourceNorm hw hδ hd h).UnitSums := by
  intro A B m f hf
  change SumFrame.norm (P.layout A) (P.layout B) a w (P.eval.map (∑ i, f i)) ≤ 1
  rw [Functor.map_sum]
  exact CoordinateExtension.norm_sum_le w hw _ (SumFrame.basis (P.layout A) (P.layout B) a)
    (fun _ => rfl) _ _ _ hf

namespace SumFrame
variable {X : D} (x : SumFrame L X) {t : FusionTree I}

theorem column_bound (i) (f : t.obj L ⟶ (x.label i).obj L)
    (hf : a.sizes w t (x.label i) f ≤ 1) :
    norm (one (k := ℂ) L t) x a w (f ≫ x.ι i) ≤ 1 := by
  rw [norm_le_iff]
  intro _ j
  dsimp only [BlockFrame.entry,one]
  rw [Category.id_comp,Category.assoc]
  by_cases he : i = j
  · subst j; rwa [x.diag,Category.comp_id]
  · rw [x.off i j he,comp_zero]
    simp [Lattice.sizes,basisSize]

theorem row_bound (i) (f : (x.label i).obj L ⟶ t.obj L)
    (hf : a.sizes w (x.label i) t f ≤ 1) :
    norm x (one (k := ℂ) L t) a w (x.π i ≫ f) ≤ 1 := by
  rw [norm_le_iff]
  intro j _
  dsimp only [BlockFrame.entry,one]
  rw [Category.comp_id,← Category.assoc]
  by_cases he : j = i
  · subst j; rwa [x.diag,Category.id_comp]
  · rw [x.off j i he,zero_comp]
    simp [Lattice.sizes,basisSize]

end SumFrame
end FusionTree
end CatLib.Frobenius
