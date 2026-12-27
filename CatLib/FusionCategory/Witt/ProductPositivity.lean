/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:30:21 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.Witt.Uniqueness
public import CatLib.FusionCategory.Dimension.ExteriorProduct
public import CatLib.TensorCategory.Ribbon.Basic

/-! # Categorical dimension and pseudo-unitarity of Witt products

A complementary pair of braided tensor embeddings `F : X ⥤ Z` and `G : Y ⥤ Z`
identifies the simple objects of `Z` with the pairs `F(i) ⊗ G(j)`. Their squared
norms are `|i|² * |j|²`. This gives `dim(Z) = dim(X) * dim(Y)` before assuming
any of the categories is pseudo-unitary.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.Witt.Product
open FusionCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Model k} (p : Product X Y Z)

/-- A simple representing the pair `(i,j)` has squared norm `|i|² * |j|²` for
arbitrary choices of comparisons with the double dual. -/
theorem squaredNorm_pair (i : SimpleClass X.C) (j : SimpleClass Y.C) (l : SimpleClass Z.C)
    (e : l.rep ≅ p.F.obj i.rep ⊗ p.G.obj j.rep)
    (s : i.rep ≅ (doubleDual X.C).obj i.rep) (t : j.rep ≅ (doubleDual Y.C).obj j.rep)
    (w : l.rep ≅ (doubleDual Z.C).obj l.rep) :
    squaredNormOfIso k w = squaredNormOfIso k s * squaredNormOfIso k t :=
  squaredNormOfIso_pair k p.F p.G
    (FusionImage.simple k p.F p.ff i.rep)
    (FusionImage.simple k p.G p.gg j.rep)
    e s t w

include p in
/-- The categorical global dimension is multiplicative for complementary
embeddings, independently of choices of comparisons or pivotal structures. -/
theorem categoricalDimOfIso_mul [CharZero k]
    (s : ∀ i : SimpleClass X.C, i.rep ≅ (doubleDual X.C).obj i.rep)
    (t : ∀ j : SimpleClass Y.C, j.rep ≅ (doubleDual Y.C).obj j.rep)
    (w : ∀ l : SimpleClass Z.C, l.rep ≅ (doubleDual Z.C).obj l.rep) :
    categoricalDimOfIso k w = categoricalDimOfIso k s * categoricalDimOfIso k t :=
  categoricalDimOfIso_pair k p.F p.G
    (fun i => FusionImage.simple k p.F p.ff i.rep)
    (fun j => FusionImage.simple k p.G p.gg j.rep)
    p.simplePairs.1 p.simplePairs.2 s t w

/-- A Witt product of pseudo-unitary categories is pseudo-unitary.
Both sides of `dim(Z) = FPdim(Z)` factor through the two embeddings. -/
theorem pseudoUnitary {X Y Z : Model ℂ} (p : Product X Y Z)
    (hx : IsPseudoUnitary X.C) (hy : IsPseudoUnitary Y.C) : IsPseudoUnitary Z.C := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  refine ⟨fun l => drinfeldIso l.rep, ?_⟩
  rw [p.categoricalDimOfIso_mul s t, hs, ht, ← p.globalFPDim, Complex.ofReal_mul]

end CatLib.Witt.Product
