/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:22:01 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Amplification
public import CatLib.OperatorAlgebra.Subfactor.Theorems

/-! # Index restrictions for finite-depth subfactors in standard form -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
  {F : Standard N} {G : Standard M}

open FiniteDepth
namespace Embedding.Amplification
variable {S : Embedding F G} (A : Amplification S)

theorem independent (B : Amplification S) : A.jonesIndex = B.jonesIndex :=
  A.index_eq.trans ((A.finite.index_eq B.finite).trans B.index_eq.symm)

variable {I : Type} [Finite I] (T : System ℂ I S.bimodule)

/-- Theorem 1.0.3 in the standard form and free-module convention
for the principal graph. -/
theorem principal_tail (Γ : RootedGraph) (a : Γ.V → Γ.V → ℕ)
    (entries : ∀ i j, Γ.adj i j = a i j) {n : ℕ} (large : RootedGraph.adjacencyCutoff a ≤ n)
    (p : (A.finite.decomposition T).IsPrincipal (Γ.tail n)) : (Γ.tail n).IsAD :=
  A.finite.principal_tail T Γ a entries large p

theorem principal_index {Γ : RootedGraph} (p : (A.finite.decomposition T).IsPrincipal Γ) :
    (A.jonesIndex : ℂ) = Γ.index :=
  (congrArg Complex.ofReal A.index_eq).trans (A.finite.index_of_principal T p)

include T in
theorem cyclotomic : IsCyclotomicInteger (A.jonesIndex : ℂ) := by
  rw [A.index_eq]
  exact A.finite.cyclotomic T

include T in
/-- Theorem 1.0.8 for the trace of VV†. -/
theorem small_index (lo : 4 < A.jonesIndex) (hi : A.jonesIndex ≤ 4 + 10/33) :
    A.jonesIndex = 3 + 2 * Real.cos (2*Real.pi/7) ∨
    A.jonesIndex = (5 + Real.sqrt 13)/2 := by
  rw [A.index_eq] at lo hi ⊢
  exact A.finite.small_index T lo hi

end Embedding.Amplification

end CatLib.Subfactor
