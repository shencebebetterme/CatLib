/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:09:20 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.EvenPart
public import CatLib.OperatorAlgebra.Subfactor.Separable
public import CatLib.FusionCategory.FiniteDepth.AlgebraGraph
public import CatLib.FusionCategory.FiniteDepth.Separable
public import CatLib.FusionCategory.Dimension.EffectiveGraphIndex

/-! # The index and the principal graph from finite-depth bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]

open FiniteDepth MonoidalCategory
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
variable {P : Inclusion N M} {B : Basis P} {I : Type} [Finite I]

namespace Basis

@[instance_reducible] def evenAlgebra (B : Basis P) :
    MonObj (tensorGenerator B.canonical) := by
  let := B.algebra
  exact FiniteDepth.algebra B.canonical

theorem even_separable (B : Basis P) :
    letI := B.evenAlgebra
    IsSeparableAlgebraObject (tensorGenerator B.canonical) := by
  let := B.algebra
  exact FiniteDepth.separable _ B.separable

end Basis

namespace Depth
variable (D : Depth B I)

/-- The even vertices label summands of tensor powers of the basic
bimodule. The odd vertices label simple right modules over the canonical
algebra. Edges are induction multiplicities. -/
def IsPrincipal (G : RootedGraph) : Prop :=
  letI := D.toSystem.schur.abelian
  letI := D.toSystem.rigid
  letI := D.evenPart
  letI := B.evenAlgebra
  Nonempty (G.Bipartite (incidence ℂ (tensorGenerator B.canonical)))

theorem index_of_principal {G : RootedGraph} (g : D.IsPrincipal G) :
    (B.index : ℂ) = G.index := by
  let := D.toSystem.schur.abelian
  let := D.toSystem.rigid
  let := D.evenPart
  let := B.evenAlgebra
  rw [← D.index]
  exact graph ℂ _ B.even_separable g.some

theorem principal_tail (G : RootedGraph) (A : G.V → G.V → ℕ)
    (entries : ∀ i j, G.adj i j = A i j) {n : ℕ} (large : RootedGraph.adjacencyCutoff A ≤ n)
    (g : D.IsPrincipal (G.tail n)) : (G.tail n).IsAD := by
  let := D.toSystem.schur.abelian
  let := D.toSystem.rigid
  let := D.evenPart
  exact (FusionCategory.effective_graph_exclusion G A entries large).resolve_right fun h =>
    h ℂ (Envelope B.canonical) (tensorGenerator B.canonical)
      ((congrArg Complex.ofReal D.index).trans (D.index_of_principal g))

include D in
theorem cyclotomic : IsCyclotomicInteger (B.index : ℂ) := by
  let := D.toSystem.schur.abelian
  let := D.toSystem.rigid
  let := D.evenPart
  rw [← D.index]
  exact FusionCategory.fp_cyclotomic ℂ _

include D in
/-- Calegari–Morrison–Snyder, Theorem 1.0.8, in the basis presentation.
No numerical comparison or module category is supplied. -/
theorem small_index (lo : 4 < B.index) (hi : B.index ≤ 4 + 10/33) :
    B.index = 3 + 2 * Real.cos (2*Real.pi/7) ∨ B.index = (5 + Real.sqrt 13)/2 := by
  let := D.toSystem.schur.abelian
  let := D.toSystem.rigid
  let := D.evenPart
  let := B.evenAlgebra
  rw [← D.index] at lo hi ⊢
  exact FiniteDepth.small ℂ _ B.even_separable lo hi

end Depth

end CatLib.Subfactor
