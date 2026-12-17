/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:18:47 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.LinkCancellation
public import CatLib.TwoCategory.StateSum.Incidence.LinkFactors
public import Mathlib.Data.Finset.Sort

/-! # The edge factors of the normalized 10j action cancel

Douglas–Reutter, Lemma 4.1.5, combinatorial calculation on pp. 75–76.
We order the vertices of each face, expand the cycle of consecutive
edges and its long edge, then collect factors over the whole complex.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Incidence
open scoped Classical
variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    {A : Type*} [CommGroup A] (w : Finset V → A)

/-- The triangle factor in the comparison of normalized actions. -/
def triangleFactor (s : Face K 2) : A :=
  let v := s.val.orderEmbOfFin s.property.2
  w {v 0, v 1} * w {v 1, v 2} * w {v 0, v 2}

/-- The tetrahedron factor in the comparison of normalized actions. -/
def tetrahedronFactor (s : Face K 3) : A :=
  let v := s.val.orderEmbOfFin s.property.2
  w {v 0, v 1} * w {v 1, v 2} * w {v 2, v 3} * w {v 0, v 3}

/-- The pentachoron factor in the comparison of normalized actions. -/
def pentachoronFactor (s : Face K 4) : A :=
  let v := s.val.orderEmbOfFin s.property.2
  w {v 0, v 1} * w {v 1, v 2} * w {v 2, v 3} * w {v 3, v 4} * w {v 0, v 4}

variable [Fintype V]

private theorem triangle_expand (s : Face K 2) :
    triangleFactor w s =
      subfaceProd (faceRelations K).ef (fun t => w t.val) s := by
  let v := s.val.orderEmbOfFin s.property.2
  have h := triangle_factors w v v.strictMono
  rw [show Finset.univ.image v = s.val from s.val.image_orderEmbOfFin_univ _] at h
  simp only [faceRelations, subfaceProd_eq_powersetCard K 1 w]
  exact h

private theorem tetrahedron_expand (s : Face K 3) :
    tetrahedronFactor w s =
      subfaceProd (faceRelations K).et (fun t => w t.val) s *
      (subfaceProd (faceRelations K).ft (fun t => w (longEdge t.val)) s)⁻¹ *
      w (longEdge s.val) ^ 2 := by
  let v := s.val.orderEmbOfFin s.property.2
  have h := tetrahedron_factors w v v.strictMono
  rw [show Finset.univ.image v = s.val from s.val.image_orderEmbOfFin_univ _] at h
  simp only [faceRelations, subfaceProd_eq_powersetCard K 1 w,
    subfaceProd_eq_powersetCard K 2 (fun t => w (longEdge t))]
  exact h

private theorem pentachoron_expand (s : Face K 4) :
    pentachoronFactor w s =
      subfaceProd (faceRelations K).ep (fun t => w t.val) s *
      (subfaceProd (faceRelations K).fp (fun t => w (longEdge t.val)) s)⁻¹ *
      subfaceProd (faceRelations K).tp (fun t => w (longEdge t.val)) s := by
  let v := s.val.orderEmbOfFin s.property.2
  have h := pentachoron_factors w v v.strictMono
  rw [show Finset.univ.image v = s.val from s.val.image_orderEmbOfFin_univ _] at h
  simp only [faceRelations, subfaceProd_eq_powersetCard K 1 w,
    subfaceProd_eq_powersetCard K 2 (fun t => w (longEdge t)),
    subfaceProd_eq_powersetCard K 3 (fun t => w (longEdge t))]
  exact h

variable (K)

/-- The discrepancy before expanding any local factors. In particular
the edge contribution is the inverse square of its trace factor. -/
def discrepancy : A :=
  (∏ e : Face K 1, w e.val ^ 2)⁻¹ * (∏ f : Face K 2, triangleFactor w f) *
    (∏ t : Face K 3, tetrahedronFactor w t)⁻¹ * ∏ p : Face K 4, pentachoronFactor w p

/-- Each multiplicity in the actual cycle products is cancelled by the
corresponding coface counts. -/
theorem discrepancy_eq_one (h : LinkEuler K) : discrepancy K w = 1 := by
  simp only [discrepancy, triangle_expand, tetrahedron_expand, pentachoron_expand]
  exact gamma_eq_one_of_links K h (fun e => w e.val)
    (fun t => w (longEdge t.val)) (fun t => w (longEdge t.val))

end CatLib.TwoCategory.StateSum.Incidence
