/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:20:50 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.CStar
public import CatLib.OperatorAlgebra.Subfactor.Bimodule

/-! # Subfactor index obstructions in tracial standard form -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
  {F : Standard N} {G : Standard M}

open FiniteDepth
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
namespace FiniteIndex
variable {S : Embedding F G} (D : FiniteIndex S) {I : Type} [Finite I]
  (T : System ℂ I S.bimodule)

/-- The finite list of simple N–N bimodules in the powers of M suffices. -/
def decomposition : Depth D.basis I := by
  let : PartialOrder N := CStarAlgebra.spectralOrder N
  let : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N
  exact depth (D.system T)

include T in
theorem index_dimension :
    letI := (D.system T).schur.abelian
    letI := (D.system T).rigid
    letI := (D.decomposition T).evenPart
    fusionFPDim ℂ (tensorGenerator D.basis.canonical) = D.index :=
  (D.decomposition T).index.trans D.basis_index

include T in
theorem cyclotomic : IsCyclotomicInteger (D.index : ℂ) := by
  rw [← D.basis_index]
  exact (D.decomposition T).cyclotomic

theorem index_of_principal {Γ : RootedGraph} (p : (D.decomposition T).IsPrincipal Γ) :
    (D.index : ℂ) = Γ.index :=
  (congrArg Complex.ofReal D.basis_index.symm).trans ((D.decomposition T).index_of_principal p)

/-- Calegari–Morrison–Snyder, Theorem 1.0.3. -/
theorem principal_tail (Γ : RootedGraph) (A : Γ.V → Γ.V → ℕ)
    (entries : ∀ i j, Γ.adj i j = A i j) {n : ℕ} (large : RootedGraph.adjacencyCutoff A ≤ n)
    (p : (D.decomposition T).IsPrincipal (Γ.tail n)) : (Γ.tail n).IsAD :=
  (D.decomposition T).principal_tail Γ A entries large p

include T in
/-- Calegari–Morrison–Snyder, Theorem 1.0.8. -/
theorem small_index (lo : 4 < D.index) (hi : D.index ≤ 4 + 10/33) :
    D.index = 3 + 2 * Real.cos (2*Real.pi/7) ∨ D.index = (5 + Real.sqrt 13)/2 := by
  rw [← D.basis_index] at lo hi ⊢
  exact (D.decomposition T).small_index lo hi

end FiniteIndex

end CatLib.Subfactor
