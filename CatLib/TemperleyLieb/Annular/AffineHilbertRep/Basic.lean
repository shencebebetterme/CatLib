/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TemperleyLieb.Annular.AffineHilbertRep
public import CatLib.TemperleyLieb.Annular.Representation.InvariantOfRep

@[expose] public section
namespace CatLib

/-
Hilbert representations of the affine Temperley-Lieb category: composites, irreducibility and
the representations in which whole turns act trivially.
-/

/-!
# Hilbert representations of the affine Temperley–Lieb category

The morphisms are handled as pairs of a scalar and a shaded diagram, as for the annular category.

## Main results

* `AnnularTL.DiagramRep.IsIrreducible.dense_span_range_map`: in an irreducible representation
  the images of a nonzero vector span a dense subspace of each space.
* `AnnularTL.DiagramRep.IsIrreducible.unitarilyEquivalent_of_inner_eq`: two irreducible
  representations with vectors of the same state are unitarily equivalent.
* `AnnularTL.DiagramRep.toAnnular`: a representation in which diagrams that differ by whole
  turns act alike is one of the annular category.
-/

universe u v

open scoped InnerProductSpace
open AnnularTL AnnularTL.HilbertRep

namespace AnnularTL.DiagramRep

variable {δ : ℝ}

/-- In an irreducible representation the images of a nonzero vector under the diagrams to one
boundary span a dense subspace. -/
theorem IsIrreducible.dense_span_range_map {V : AffineHilbertRep.{u} δ} (hV : V.IsIrreducible)
    {x : ShadedObj} {v : V.space x} (hv : v ≠ 0) (y : ShadedObj) :
    Dense (Submodule.span ℂ (Set.range fun D : ShadedDiagram x y => V.map D v) :
      Set (V.space y)) := by
  have h := StarFamily.span_range_act_topologicalClosure_eq_top (H := ScaledDiagram) (V := V.space)
    (act := V.act) (scaledComp δ (fun E D => E.2.comp D.2)) (V.act_scaledComp (fun E D => E.2.comp D.2)) scaledId V.act_scaledId (closedIrreducible hV) hv y
  refine (Submodule.dense_iff_topologicalClosure_eq_top.2 h).mono (Submodule.span_le.2 ?_)
  rintro _ ⟨f, rfl⟩
  exact Submodule.smul_mem _ f.1 (Submodule.subset_span ⟨f.2, rfl⟩)

/-- Two irreducible representations are unitarily equivalent if a nonzero vector of the one and a
vector of the other, at the same boundary, have the same inner products with their images. -/
theorem IsIrreducible.unitarilyEquivalent_of_inner_eq {V : AffineHilbertRep.{u} δ}
    {W : AffineHilbertRep.{v} δ} (hV : V.IsIrreducible) (hW : W.IsIrreducible) {x : ShadedObj}
    {v : V.space x} (hv : v ≠ 0) {w : W.space x}
    (h : ∀ D : ShadedDiagram x x, ⟪v, V.map D v⟫_ℂ = ⟪w, W.map D w⟫_ℂ) :
    V.UnitarilyEquivalent W := by
  obtain ⟨U, hU, -⟩ := StarFamily.exists_intertwiner_of_state_eq (H := ScaledDiagram)
    (V := V.space) (W := W.space) (act := V.act) (act' := W.act) (scaledComp δ (fun E D => E.2.comp D.2)) (V.act_scaledComp (fun E D => E.2.comp D.2))
    (W.act_scaledComp (fun E D => E.2.comp D.2)) scaledId V.act_scaledId W.act_scaledId (scaledAdjoint (fun D => D.2.adjoint)) (V.inner_act (fun D => D.2.adjoint)) (W.inner_act (fun D => D.2.adjoint))
    (closedIrreducible hV) (closedIrreducible hW) hv (w := w) fun f => by
      simp only [act, smul_apply, inner_smul_right, h f.2]
  refine ⟨U, fun x y D a => ?_⟩
  simpa [act] using hU x y (1, D) a

/-- A representation of the affine category in which diagrams that differ by whole turns act alike,
as a representation of the annular category. -/
noncomputable def toAnnular (V : AffineHilbertRep.{u} δ)
    (h : ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
      V.map D = V.map D') : ShadedRep.{u} δ where
  toDiagramRep := V
  map_eq_of_looselyEquivalent := h _ _

/-- An affine action descends exactly when a whole turn acts trivially. -/
theorem exists_annular_iff (V : AffineHilbertRep.{u} δ) :
    (∃ W : ShadedRep.{u} δ, W.toDiagramRep = V) ↔
      ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
        V.map D = V.map D' := by
  constructor
  · rintro ⟨W, rfl⟩ x y D D' h
    exact W.map_eq_of_looselyEquivalent D D' h
  exact fun h => ⟨V.toAnnular h, rfl⟩

end AnnularTL.DiagramRep
