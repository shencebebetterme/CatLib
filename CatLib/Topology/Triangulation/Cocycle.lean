/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R580.
-/
module

public import CatLib.Topology.Triangulation.FlatColouring
public import CatLib.GroupTheory.AssociatorCoboundary
public import CatLib.Topology.Triangulation.Cohomology
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Simplicial phases of a multiplicative three-cocycle

For any abelian coefficient group we evaluate a cocycle on ordered tetrahedra.
A prism over each triangle records a change of vertex frames. Its four contributions
give the ratio of the two weights on each tetrahedron, hence cancel on any cycle.
-/

open CatLib

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {G A : Type*} [Group G] [CommGroup A]

namespace FlatColouring

/-- The prism cochain for a change of framing, with the original and transformed
triangles connected by vertical edges labelled by `p`, `q`, `r`. -/
def prism (ω : G → G → G → A) (a b p q r a' b' : G) : A :=
  ω p a' b' * ω a b r / ω a q b'

theorem prism_identity {ω : G → G → G → A} (hω : IsAssociatorCocycle ω)
    {a b c p q r s a' b' c' : G} (ha : a * q = p * a') (hb : b * r = q * b')
    (hc : c * s = r * c') :
    ω a' b' c' / ω a b c =
      prism ω b c q r s b' c' / prism ω (a*b) c p r s (a'*b') c' *
      prism ω a (b*c) p q s a' (b'*c') / prism ω a b p q r a' b' := by
  have h1 := congrArg Additive.ofMul (hω p a' b' c')
  have h2 := congrArg Additive.ofMul (hω a q b' c')
  have h3 := congrArg Additive.ofMul (hω a b r c')
  have h4 := congrArg Additive.ofMul (hω a b c s)
  rw [ha] at h2
  rw [hb] at h3
  rw [hc] at h4
  apply Additive.ofMul.injective
  simp only [prism, ofMul_div, ofMul_mul] at *
  linear_combination (norm := abel) h2 + h4 - h1 - h3

/-- The tetrahedral cochain pulled back along a flat colouring. -/
def tetrahedron (ω : G → G → G → A) (g : T.FlatColouring G) (s : T.Simplex 3) : A :=
  ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide))) (g (s.edge 2 3 (by decide)))

/-- Its pairing with the fundamental cycle of the triangulation. -/
noncomputable def phase (o : T.Orientation 3) (ω : G → G → G → A) (g : T.FlatColouring G) : A :=
  ∏ s : T.Simplex 3, tetrahedron ω g s ^ (o.sign s : ℤ)

/-- A change of trivialization at the vertices. -/
def IsGauge (g g' : T.FlatColouring G) (v : Fin T.numVertices → G) : Prop :=
  ∀ e : T.Simplex 1, g e * v (e.vertex 1) = v (e.vertex 0) * g' e

def prismCochain (ω : G → G → G → A) (g g' : T.FlatColouring G)
    (v : Fin T.numVertices → G) (s : T.Simplex 2) : A :=
  prism ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
    (v (s.vertex 0)) (v (s.vertex 1)) (v (s.vertex 2))
    (g' (s.edge 0 1 (by decide))) (g' (s.edge 1 2 (by decide)))

theorem _root_.TriangulationB.Simplex.face_edge {d : ℕ} (s : T.Simplex (d + 1))
    (k : Fin (d + 2)) (i j : Fin (d + 1)) (h : i < j) :
    (s.face k).edge i j h =
      s.edge (k.succAbove i) (k.succAbove j) (Fin.strictMono_succAbove k h) := by
  apply Subtype.ext
  simp only [Simplex.edge, Simplex.face_vertex]

theorem edge02 (s : T.Simplex 3) (f : T.FlatColouring G) : f (s.edge 0 1 (by decide)) * f (s.edge 1 2 (by decide)) =
      f (s.edge 0 2 (by decide)) := by
  simpa only [Simplex.face_edge] using! f.flat (s.face 3)

theorem edge13 (s : T.Simplex 3) (f : T.FlatColouring G) : f (s.edge 1 2 (by decide)) * f (s.edge 2 3 (by decide)) =
      f (s.edge 1 3 (by decide)) := by
  simpa only [Simplex.face_edge] using! f.flat (s.face 0)

theorem IsGauge.boundary {ω : G → G → G → A} (hω : IsAssociatorCocycle ω)
    {g g' : T.FlatColouring G} {v : Fin T.numVertices → G} (hv : IsGauge g g' v)
    (s : T.Simplex 3) :
    tetrahedron ω g' s / tetrahedron ω g s =
      ∏ i : Fin 4, prismCochain ω g g' v (s.face i) ^ ((-1 : ℤ) ^ i.val) := by
  have e := fun (i j : Fin 4) (h : i < j) => hv (s.edge i j h)
  simp only [Simplex.edge_vertex_zero, Simplex.edge_vertex_one] at e
  have h := prism_identity hω (e 0 1 (by decide)) (e 1 2 (by decide)) (e 2 3 (by decide))
  rw [edge02, edge02, edge13, edge13] at h
  rw [Fin.prod_univ_four]
  simp only [prismCochain, Simplex.face_edge, Simplex.face_vertex, div_eq_mul_inv] at *
  norm_num
  exact h

/-- The bar cocycle pulls back to a simplicial cocycle along the flat connection. -/
theorem tetrahedron_cocycle {ω : G → G → G → A} (hω : IsAssociatorCocycle ω)
    (g : T.FlatColouring G) : tetrahedron ω g ∈ (T.coboundary A 3).ker := by
  apply MonoidHom.mem_ker.mpr
  funext s
  have h02 : g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) =
      g (s.edge 0 2 (by decide)) := by
    simpa only [Simplex.face_edge] using! g.flat ((s.face 4).face 3)
  have h13 : g (s.edge 1 2 (by decide)) * g (s.edge 2 3 (by decide)) =
      g (s.edge 1 3 (by decide)) := by
    simpa only [Simplex.face_edge] using! g.flat ((s.face 4).face 0)
  have h24 : g (s.edge 2 3 (by decide)) * g (s.edge 3 4 (by decide)) =
      g (s.edge 2 4 (by decide)) := by
    simpa only [Simplex.face_edge] using! g.flat ((s.face 0).face 0)
  have h := hω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
    (g (s.edge 2 3 (by decide))) (g (s.edge 3 4 (by decide)))
  rw [h02, h13, h24] at h
  change (∏ i : Fin 5, tetrahedron ω g (s.face i) ^ ((-1 : ℤ) ^ i.val)) = 1
  rw [Fin.prod_univ_succ, Fin.prod_univ_four]
  simp only [tetrahedron, Simplex.face_edge]
  norm_num
  simp only [← mul_assoc]
  change (ω (g (s.edge 1 2 (by decide))) (g (s.edge 2 3 (by decide))) (g (s.edge 3 4 (by decide)))) *
      (ω (g (s.edge 0 2 (by decide))) (g (s.edge 2 3 (by decide))) (g (s.edge 3 4 (by decide))))⁻¹ *
      (ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 3 (by decide))) (g (s.edge 3 4 (by decide)))) *
      (ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide))) (g (s.edge 2 4 (by decide))))⁻¹ *
      (ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide))) (g (s.edge 2 3 (by decide)))) = 1
  apply Additive.ofMul.injective
  have hh := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at *
  linear_combination (norm := abel) -hh

/-- Pullback of the bar class to simplicial cohomology. -/
def pullback {ω : G → G → G → A} (hω : IsAssociatorCocycle ω)
    (g : T.FlatColouring G) : T.ThirdCohomology A :=
  QuotientGroup.mk (⟨_, tetrahedron_cocycle hω g⟩ : (T.coboundary A 3).ker)

theorem IsGauge.pullback_eq {ω : G → G → G → A} (hω : IsAssociatorCocycle ω)
    {g g' : T.FlatColouring G} {v : Fin T.numVertices → G} (hv : IsGauge g g' v) :
    g'.pullback hω = g.pullback hω := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  exact ⟨prismCochain ω g g' v, funext fun s => (hv.boundary hω s).symm⟩

/-- The characteristic class depends only on the associator cohomology class. -/
theorem pullback_eq_of_cohomologous {ω η : G → G → G → A} (hω : IsAssociatorCocycle ω)
    (hη : IsAssociatorCocycle η) (h : AssociatorCohomologous ω η) (g : T.FlatColouring G) :
    g.pullback hω = g.pullback hη := by
  obtain ⟨j, hj⟩ := h
  apply QuotientGroup.eq_iff_div_mem.mpr
  let f := fun s : T.Simplex 2 => j (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
  refine ⟨f, funext fun s => ?_⟩
  change (∏ i : Fin 4, f (s.face i) ^ ((-1 : ℤ) ^ i.val)) =
    tetrahedron ω g s / tetrahedron η g s
  rw [tetrahedron, hj, tetrahedron, mul_div_cancel_left, associatorCoboundary,
    edge02, edge13, Fin.prod_univ_four]
  simp only [f, Simplex.face_edge]
  norm_num
  have key (a b c d : A) : a * b⁻¹ * c * d⁻¹ = (a * c) / (b * d) := by
    simp only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simpa only [f, Simplex.face_edge] using!
    key (f (s.face 0)) (f (s.face 1)) (f (s.face 2)) (f (s.face 3))

theorem evaluate_pullback {ω : G → G → G → A} (hω : IsAssociatorCocycle ω)
    (o : T.Orientation 3) (g : T.FlatColouring G) :
    o.evaluate (g.pullback hω) = g.phase o ω := rfl

end FlatColouring

end TriangulationB
