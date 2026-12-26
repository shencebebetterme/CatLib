/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:47:16 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.Vertices
public import CatLib.OperatorAlgebra.Subfactor.FullProjection

/-! # The even part and the index from finitely many simple bimodule classes -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor.Embedding
open CategoryTheory MonoidalCategory FiniteDepth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
    {F : Standard N} {G : Standard M} (S : Embedding F G)

/-- Calegari–Morrison–Snyder, §3. Only finitely many isomorphism
classes of simple N–N bimodules occur as summands of powers of M.
Simplicity uses the scalar intertwiner criterion. -/
def HasFiniteDepth : Prop := (Vertices ℂ S.bimodule).Finite

namespace Amplification
variable {S} (A : Amplification S) (h : S.HasFiniteDepth)

include A in
theorem depth_iff_full : S.HasFiniteDepth ↔ ∃ n, Full (stepProjection S.unitRetract n) :=
  vertices_iff S.unitRetract A.level

include A in
theorem depth_iff_system :
    S.HasFiniteDepth ↔ ∃ (I : Type) (_ : Finite I), Nonempty (System ℂ I S.bimodule) :=
  A.depth_iff_full.trans A.finite_depth_iff.symm

/-- Small labels, chosen from the block decomposition at a full step. -/
def labels := (A.depth_iff_system.mp h).choose

instance : Finite (A.labels h) := (A.depth_iff_system.mp h).choose_spec.choose

def summands : System ℂ (A.labels h) S.bimodule :=
  (A.depth_iff_system.mp h).choose_spec.choose_spec.some

def vertices : A.labels h ≃ Vertices ℂ S.bimodule := (A.summands h).vertexEquiv

def even : Depth A.finite.basis (A.labels h) := A.finite.decomposition (A.summands h)

include h in
/-- Jones index as the Frobenius–Perron dimension of the basic bimodule
in the resulting fusion category. No decomposition data are assumed. -/
theorem index_dimension :
    letI := (A.even h).toSystem.schur.abelian
    letI := (A.even h).toSystem.rigid
    letI := (A.even h).evenPart
    fusionFPDim ℂ (tensorGenerator A.finite.basis.canonical) = A.jonesIndex :=
  (A.even h).index.trans (A.finite.basis_index.trans A.index_eq.symm)

include h in
theorem cyclotomic_of_finite_depth : IsCyclotomicInteger (A.jonesIndex : ℂ) :=
  A.cyclotomic (A.summands h)

theorem graph_index {Γ : RootedGraph} (p : (A.even h).IsPrincipal Γ) :
    (A.jonesIndex : ℂ) = Γ.index :=
  A.principal_index (A.summands h) p

end Amplification
end CatLib.Subfactor.Embedding
