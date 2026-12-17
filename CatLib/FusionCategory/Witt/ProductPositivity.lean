/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:30:21 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.Witt.Uniqueness
public import CatLib.TensorCategory.Pivotal.PairingNorm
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
    squaredNormOfIso k w = squaredNormOfIso k s * squaredNormOfIso k t := by
  let := FusionImage.simple k p.F p.ff i.rep
  let := FusionImage.simple k p.G p.gg j.rep
  let f := drinfeldIso (p.F.obj i.rep)
  let g := drinfeldIso (p.G.obj j.rep)
  exact (squaredNormOfIso_tensor k e f g w).trans
    (congrArg₂ (· * ·) (squaredNormOfIso_map k p.F s f) (squaredNormOfIso_map k p.G t g))

include p in
/-- The categorical global dimension is multiplicative for complementary
embeddings, independently of choices of comparisons or pivotal structures. -/
theorem categoricalDimOfIso_mul [CharZero k]
    (s : ∀ i : SimpleClass X.C, i.rep ≅ (doubleDual X.C).obj i.rep)
    (t : ∀ j : SimpleClass Y.C, j.rep ≅ (doubleDual Y.C).obj j.rep)
    (w : ∀ l : SimpleClass Z.C, l.rep ≅ (doubleDual Z.C).obj l.rep) :
    categoricalDimOfIso k w = categoricalDimOfIso k s * categoricalDimOfIso k t := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := X.C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Y.C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Z.C)
  let := Fintype.ofFinite (SimpleClass X.C)
  let := Fintype.ofFinite (SimpleClass Y.C)
  let := Fintype.ofFinite (SimpleClass Z.C)
  have h := p.sum_simples (fun l => squaredNormOfIso k (w l))
    (fun i j => squaredNormOfIso k (s i) * squaredNormOfIso k (t j))
    (fun i j l e => p.squaredNorm_pair i j l e (s i) (t j) (w l))
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul] at h
  exact h

/-- A Witt product of pseudo-unitary categories is pseudo-unitary.
Both sides of `dim(Z) = FPdim(Z)` factor through the two embeddings. -/
theorem pseudoUnitary {X Y Z : Model ℂ} (p : Product X Y Z)
    (hx : IsPseudoUnitary X.C) (hy : IsPseudoUnitary Y.C) : IsPseudoUnitary Z.C := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  refine ⟨fun l => drinfeldIso l.rep, ?_⟩
  rw [p.categoricalDimOfIso_mul s t, hs, ht, ← p.globalFPDim, Complex.ofReal_mul]

end CatLib.Witt.Product
