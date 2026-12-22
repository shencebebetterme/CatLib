/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:12:21 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Index
public import CatLib.OperatorAlgebra.Subfactor.Gram
public import CatLib.OperatorAlgebra.Subfactor.Powers

/-! # Finite-depth C⋆-inclusions from the bimodule decomposition alone -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FiniteDepth
variable {N M : Type} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  [Ring M] [StarRing M] [Algebra ℂ M]
  {P : Inclusion N M} {B : Basis P} {I : Type}
  (S : System ℂ I B.canonical)

/-- The Gram projections are constructed from the idempotents on the
tensor powers. The input consists only of the simple summands. -/
def depth : Depth B I := by
  choose d h using fun i => (B.summand_frame (S.obj i) (S.occurs i)).some.orthogonalize
  exact ⟨S,d,h⟩

variable [Finite I]

include S in
theorem small_index (lo : 4 < B.index) (hi : B.index ≤ 4 + 10/33) :
    B.index = 3 + 2 * Real.cos (2*Real.pi/7) ∨ B.index = (5 + Real.sqrt 13)/2 :=
  (depth S).small_index lo hi

theorem principal_tail (G : RootedGraph) (A : G.V → G.V → ℕ)
    (entries : ∀ i j, G.adj i j = A i j) {n : ℕ} (large : RootedGraph.adjacencyCutoff A ≤ n)
    (g : (depth S).IsPrincipal (G.tail n)) : (G.tail n).IsAD :=
  (depth S).principal_tail G A entries large g

end CatLib.Subfactor
