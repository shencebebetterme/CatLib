/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R580.
-/
module

public import CatLib.Topology.Triangulation.FlatColouring
public import CatLib.Topology.Covering.Framing
public import CatLib.Topology.Covering.EdgeHolonomy

@[expose] public section

/-! # The flat colouring determined by a framed principal bundle -/

open CategoryTheory MulOpposite

universe u v

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- Every point of a triangulated space can be joined to a vertex of the triangulation. -/
theorem exists_joined_vertex (T : TriangulationB X) (x : X) :
    ∃ i, Joined (T.toHomeomorph (T.complex.vertex i)) x := by
  obtain ⟨i, hi⟩ := T.complex.exists_mem_openStar (T.toHomeomorph.symm x)
  refine ⟨i, ?_⟩
  have hx : T.toHomeomorph (T.toHomeomorph.symm x) = x := T.toHomeomorph.apply_symm_apply x
  rw [← hx]
  exact ⟨(T.complex.linePath (T.complex.vertex i) (T.toHomeomorph.symm x)
    (T.complex.lineMap_vertex_mem_realization' hi)).map T.toHomeomorph.continuous⟩

end TriangulationB

namespace CatLib.FiniteGauge

namespace PrincipalBundle

open AbstractSimplicialComplex

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] (T : TriangulationB X)

/-- A principal bundle over a triangulated space, read as a quotient covering map of the
realisation of the complex of the triangulation. -/
theorem isQuotientCoveringMap_realization (P : PrincipalBundle Γ X) :
    IsQuotientCoveringMap (T.toHomeomorph.symm ∘ P.proj) Γᵐᵒᵖ :=
  P.isQuotientCoveringMap.homeomorph_comp T.toHomeomorph.symm

/-- Points of a bundle over the vertices of a triangulation, as points over the vertices of the
realisation. -/
def vertexFraming (P : PrincipalBundle Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) (i : Fin T.numVertices) :
    (T.toHomeomorph.symm ∘ P.proj) ⁻¹' {T.complex.vertex i} :=
  ⟨t i, by
    have h : P.proj (t i) = T.toHomeomorph (T.complex.vertex i) := (t i).2
    change T.toHomeomorph.symm (P.proj (t i)) = T.complex.vertex i
    rw [h, Homeomorph.symm_apply_apply]⟩

/-- The flat colouring of a principal `Γ`-bundle over a triangulated space with chosen points
`t i` over the vertices: the colour of the edge from `i` to `j`, `i < j`, is the inverse of the element `g` of
`Γ` such that the lift of the edge starting at `t i` ends at `t j` moved by `g`, the group
acting on the right. -/
noncomputable def colouring (P : PrincipalBundle Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) : T.FlatColouring Γ where
  val e := (unop (T.complex.edgeHolonomy (P.isQuotientCoveringMap_realization T)
    (P.vertexFraming T t) (e.vertex 0) (e.vertex 1)))⁻¹
  property s := by
    beta_reduce
    rw [s.edge_vertex_zero, s.edge_vertex_one, s.edge_vertex_zero, s.edge_vertex_one,
      s.edge_vertex_zero, s.edge_vertex_one]
    have h := T.complex.edgeHolonomy_mul (P.isQuotientCoveringMap_realization T)
      (P.vertexFraming T t) s.2.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 0)
      (Finset.orderEmbOfFin_mem s.1 s.2.2 1) (Finset.orderEmbOfFin_mem s.1 s.2.2 2)
    change _ = (unop (T.complex.edgeHolonomy (P.isQuotientCoveringMap_realization T)
      (P.vertexFraming T t) (s.vertex 0) (s.vertex 2)))⁻¹
    change T.complex.edgeHolonomy _ _ (s.vertex 0) (s.vertex 1) *
      T.complex.edgeHolonomy _ _ (s.vertex 1) (s.vertex 2) =
        T.complex.edgeHolonomy _ _ (s.vertex 0) (s.vertex 2) at h
    rw [← h, unop_mul, mul_inv_rev]

/-- The colour of an edge, in terms of its two vertices. -/
theorem colouring_apply (P : PrincipalBundle Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) (e : T.Simplex 1) :
    P.colouring T t e = (unop (T.complex.edgeHolonomy (P.isQuotientCoveringMap_realization T)
      (P.vertexFraming T t) (e.vertex 0) (e.vertex 1)))⁻¹ :=
  rfl

/-- A morphism of principal bundles that carries chosen points over the vertices to chosen
points preserves the flat colouring. -/
theorem colouring_eq_of_hom {P Q : PrincipalBundle Γ X} (f : P ⟶ Q)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (t' : ∀ i, Q.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (h : ∀ i, f.toFun (t i) = t' i) : Q.colouring T t' = P.colouring T t := by
  refine TriangulationB.FlatColouring.ext' fun e => ?_
  rw [colouring_apply, colouring_apply,
    T.complex.edgeHolonomy_eq_of_map (P.isQuotientCoveringMap_realization T)
      (Q.isQuotientCoveringMap_realization T) f.continuous_toFun
      (fun a => congrArg T.toHomeomorph.symm (f.proj_toFun a)) f.map_smul'
      (P.vertexFraming T t) (Q.vertexFraming T t') h]

/-- Two principal bundles over a triangulated space with chosen points over the vertices and
the same flat colouring are related by a morphism that carries the chosen points to the chosen
points. -/
theorem exists_hom_of_colouring_eq (P Q : PrincipalBundle Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (t' : ∀ i, Q.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (h : P.colouring T t = Q.colouring T t') : ∃ f : P ⟶ Q, ∀ i, f.toFun (t i) = t' i := by
  obtain ⟨φ, hφ, hφp, hφG, hφs⟩ := T.complex.exists_isHomeomorph_of_edgeHolonomy_eq_of_lt
    (P.isQuotientCoveringMap_realization T) (Q.isQuotientCoveringMap_realization T)
    (P.vertexFraming T t) (Q.vertexFraming T t') (by
      intro i j hij hface
      let e : T.Simplex 1 := ⟨{i, j}, hface, Finset.card_pair hij.ne⟩
      obtain ⟨h0, h1⟩ := e.vertex_eq_of_eq_pair hij rfl
      have he := congrArg (fun g : T.FlatColouring Γ => g e) h
      simp only [colouring_apply, h0, h1, inv_inj] at he
      exact unop_injective he)
  exact ⟨⟨φ, hφ.continuous, hφG, fun a => T.toHomeomorph.symm.injective (hφp a)⟩, hφs⟩

/-- Changing the frame at each vertex acts by the usual two endpoint factors.
The order of the factors follows from the use of a right principal action. -/
theorem colouring_gauge (P : PrincipalBundle Γ X)
    (t t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    ∃ v : Fin T.numVertices → Γ, ∀ e : T.Simplex 1,
      P.colouring T t e * v (e.vertex 1) = v (e.vertex 0) * P.colouring T t' e := by
  let K := T.complex
  let hp := P.isQuotientCoveringMap_realization T
  let a := P.vertexFraming T t
  let b := P.vertexFraming T t'
  let u := fun i => hp.fiberEquivGroup (a i) (b i)
  have hu (i) : u i • (a i : P.TotalSpace) = b i := hp.fiberEquivGroup_smul_self (a i)
  refine ⟨fun i => (u i).unop, fun e => ?_⟩
  let i := e.vertex 0
  let j := e.vertex 1
  have hedge := K.lineMap_vertex_vertex_mem_realization e.property.1 (i := i) (j := j)
    (Finset.orderEmbOfFin_mem e.val e.property.2 0)
    (Finset.orderEmbOfFin_mem e.val e.property.2 1)
  have h : K.edgeHolonomy hp b i j = (u i * K.edgeHolonomy hp a i j) * (u j)⁻¹ := by
    rw [edgeHolonomy, edgeHolonomy, dite_eq_left hedge, dite_eq_left hedge,
      hp.fiberEquivGroup_eq_iff]
    have hi : b i = ⟨u i • (a i : P.TotalSpace), (hp.map_smul (u i)).trans (a i).2⟩ :=
      Subtype.ext (hu i).symm
    rw [hi, hp.monodromy_smul, mul_smul, ← hu j, inv_smul_smul, mul_smul,
      hp.fiberEquivGroup_smul_self]
  change (K.edgeHolonomy hp a i j).unop⁻¹ * (u j).unop =
    (u i).unop * (K.edgeHolonomy hp b i j).unop⁻¹
  rw [h, unop_mul, unop_mul, MulOpposite.unop_inv]
  group

end PrincipalBundle

end CatLib.FiniteGauge
