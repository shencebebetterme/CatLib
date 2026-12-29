/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:57:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActionGraphIso

/-! # Changing the vertex set of an ADE action graph

An adjacency isomorphism takes each arm to an arm of the same length.
Consequently every labeling of the simples by the vertices of a fusion
graph gives the same ADE type. The labels can be chosen in the smallest
universe even when the module category is large.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction Classical
universe u v
namespace RootedGraph
variable {G : RootedGraph.{u}} {H : RootedGraph.{v}}
    (e : G.V ≃ H.V) (adj : ∀ i j, H.adj (e i) (e j) = G.adj i j)

include adj in
theorem neighbors_map (i : G.V) :
    H.neighbors (e i) = (G.neighbors i).map e.toEmbedding := by
  ext j
  obtain ⟨j,rfl⟩ := e.surjective j
  simp [adj]

include adj in
theorem Arm.map {p x : G.V} {n : ℕ} (a : G.Arm p x n) :
    H.Arm (e p) (e x) n := by
  induction a with
  | @leaf p x l =>
    refine .leaf ⟨(adj _ _).trans l.edge,fun j hj => ?_⟩
    obtain ⟨j,rfl⟩ := e.surjective j
    exact congrArg e (l.only j (by rwa [adj] at hj))
  | step edge ne all _ ih =>
    exact .step ((adj _ _).trans edge) (e.injective.ne ne)
      (by simp [neighbors_map e adj,all]) ih

include adj in
theorem IsADEAt.map {p : G.V} {h : ℕ} (d : G.IsADEAt p h) :
    H.IsADEAt (e p) h := by
  cases d with
  | single all => exact .single (by simp [neighbors_map e adj,all])
  | endpoint all a =>
    exact .endpoint (by simp [neighbors_map e adj,all]) (a.map e adj)
  | path all ne a b =>
    exact .path (by simp [neighbors_map e adj,all]) (e.injective.ne ne)
      (a.map e adj) (b.map e adj)
  | fork all xy xz yz a b c =>
    exact .fork (by simp [neighbors_map e adj,all]) (e.injective.ne xy)
      (e.injective.ne xz) (e.injective.ne yz) (a.map e adj) (b.map e adj) (c.map e adj)
  | exceptional all xy xz yz a b c lo hi =>
    exact .exceptional (by simp [neighbors_map e adj,all]) (e.injective.ne xy)
      (e.injective.ne xz) (e.injective.ne yz) (a.map e adj) (b.map e adj) (c.map e adj) lo hi

/-- Label the vertices by an arbitrary equivalent finite type. -/
def relabel (G : RootedGraph.{u}) {V : Type v} [Fintype V] (f : G.V ≃ V) :
    RootedGraph.{v} where
  V := V
  tip := f G.tip
  adj := Matrix.of fun i j => G.adj (f.symm i) (f.symm j)
  nat := fun i j => G.nat _ _
  symm := Matrix.IsSymm.ext fun i j => G.flip _ _
  diag := fun i => G.diag _
  connected := by
    intro P base step i
    obtain ⟨i,rfl⟩ := f.surjective i
    exact G.connected (fun j => P (f j)) base
      (fun j k hj h => step _ _ hj (by simpa using h)) i

end RootedGraph

namespace IsADEModuleGraph
variable {C M : Type*} [Category* C] [FusionCategory ℂ C] [Category* M]
    [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] {h : ℕ} {X : C}
    (graph : IsADEModuleGraph M X h)

include graph

theorem shape_of_adjacency {G : RootedGraph.{v}} (e : SimpleClass M ≃ G.V)
    (adj : ∀ i j, G.adj (e i) (e j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)) :
    ∃ p, G.IsADEAt p h := by
  obtain ⟨H,a,⟨p,d⟩,b⟩ := graph
  refine ⟨_,d.map (a.symm.trans e) ?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := a.surjective i
  obtain ⟨j,rfl⟩ := a.surjective j
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,b,adj]

theorem small :
    ∃ (G : RootedGraph.{0}) (e : SimpleClass M ≃ G.V), (∃ p, G.IsADEAt p h) ∧
      ∀ i j, G.adj (e i) (e j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep) := by
  obtain ⟨H,a,⟨p,d⟩,b⟩ := graph
  let f := Fintype.equivFin H.V
  let G := H.relabel f
  have m : ∀ i j, G.adj (f i) (f j) = H.adj i j := by
    intro i j
    change H.adj (f.symm (f i)) (f.symm (f j)) = _
    simp
  exact ⟨G,a.trans f,⟨_,d.map f m⟩,fun i j => (m _ _).trans (b i j)⟩

end IsADEModuleGraph
end CatLib
