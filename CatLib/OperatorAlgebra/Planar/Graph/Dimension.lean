/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:25:26 +08:00
-/
module

public import CatLib.OperatorAlgebra.Planar.Graph.Embedding
public import CatLib.OperatorAlgebra.Planar.Graph.StateSum
public import Mathlib.Data.Fintype.Vector

/-! # Loop bounds on dimensions of subfactor planar algebras -/

@[expose] public section
namespace CatLib
open ShadedPlanar

/-- Loops of a prescribed colour form a finite set when the graph is finite. -/
instance BipartiteMultigraph.finiteLoop {V : Type*} [Finite V] (G : BipartiteMultigraph V)
    (c : Colour) : Finite (G.Loop c) := by
  let := Fintype.ofFinite V
  let f : G.Loop c → V × List.Vector G.Dart (2 * c.2) :=
    fun t => (t.val.1, ⟨t.val.2, t.property.2.1⟩)
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (Prod.ext
    (congrArg (fun u : V × List.Vector G.Dart (2 * c.2) => u.1) e) (congrArg (fun u : V × List.Vector G.Dart (2 * c.2) => u.2.val) e)))

namespace ShadedPlanar

/-- The dimension of a box space is bounded by the number of based loops on its
principal graph with the same colour. -/
theorem finrank_le_card_loops {P : Colour → Type*} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] (O : Operations P) (δ : ℝ) (h : IsSubfactor O δ)
    (hfd : O.HasFiniteDepth) (c : Colour) :
    Module.finrank ℂ (P c) ≤ Nat.card ((O.principalGraph h).1.Loop c) := by
  classical
  let : Finite O.GraphVertex := (principalGraph_of_finiteDepth O δ h hfd).2.2.2.1.1
  let := Fintype.ofFinite O.GraphVertex
  let := Fintype.ofFinite ((O.principalGraph h).1.Loop c)
  obtain ⟨-, -, -, Φ, -, hinj, -⟩ := exists_embedding_graphPlanarAlgebra O δ h
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective (hinj c)

end ShadedPlanar
end CatLib
