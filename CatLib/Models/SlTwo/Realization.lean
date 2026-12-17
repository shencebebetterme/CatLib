/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:17:02 +08:00
-/
module

public import CatLib.Models.SlTwo.Unitary
public import CatLib.FusionCategory.FusionChannels.LineDecomposition
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Fusion, dimensions and the Hilbert realization of sl₂ recoupling

The tensor product splits with the canonical maps of the allowed channels.
The dimension of an arbitrary graded space is the sum of its fibre
dimensions weighted by `[a+1]`. Forgetting a choice of orthonormal bases
preserves the braiding.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.SlTwo.RecouplingData

variable {k : ℕ} (D : RecouplingData k)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The Clebsch–Gordan isomorphism with the canonical channel projections. -/
def tensorLines (a b : Weight k) :
    D.line a ⊗ D.line b ≅ ⨁ fun i : {c // fusion k a b c = 1} => D.line i.val :=
  (channels k).lineTensorIsoBiproduct (k := ℂ) a b _ (allows_iff k a b)

/-- Realization of the based ring in the actual graded category. -/
def realization : FusionTable.Realization ℂ (table_laws k) :=
  FusionTable.Realization.ofTable ℂ (table_laws k) D.Category D.labels D.categoryTable_eq

/-- The spectral dimension of the line itself is `[a+1]`. -/
theorem line_fpDim (a : Weight k) : fusionFPDim ℂ (D.line a) = qdim k a :=
  (fusionFPDim_iso ℂ (SimpleClass.repOfIso (D.line a))).symm.trans (D.fpDim a)

/-- For `X = ⨁ a, Xₐ ⊗ Vₐ`, compute `FPdim(X) = ∑ a, dim(Xₐ) * [a+1]`. -/
theorem fpDim_eq_sum (X : D.Category) :
    fusionFPDim ℂ X = ∑ a, Module.finrank ℂ (FusionChannels.Fiber X a) * qdim k a := by
  let := Fintype.ofEquiv _ D.labels
  have hf (a : Weight k) : Module.finrank ℂ ((D.labels a).rep ⟶ X) =
      Module.finrank ℂ (FusionChannels.Fiber X a) :=
    ((Linear.homCongr ℂ (SimpleClass.repOfIso (D.line a)) (Iso.refl X)).trans
      (lineHomEquivFiber a X)).finrank_eq
  rw [fusionFPDim_sum_simples, ← D.labels.sum_comp]
  simp only [hf, D.fpDim]

/-- The comparison functor has identity tensorator and sends the Hilbert
crossing to the graded crossing. -/
instance hilbertEquivalence_braided : D.hilbertEquivalence.functor.Braided where
  braided X Y := by
    let F := D.hilbertEquivalence.functor
    change 𝟙 _ ≫ (β_ (F.obj X) (F.obj Y)).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ 𝟙 _
    simp

end CatLib.SlTwo.RecouplingData
