/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:03:18 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.OddVertices

/-! # The principal graph defined by N–N and N–M bimodules -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ModuleEilenbergWatts FiniteDepth
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

theorem RootedGraph.bipartite_congr {I J K L : Type*} {a : I → J → ℕ} {b : K → L → ℕ}
    (G : RootedGraph) (l : I ≃ K) (r : J ≃ L) (h : ∀ i j, a i j = b (l i) (r j)) :
    Nonempty (G.Bipartite a) ↔ Nonempty (G.Bipartite b) := by
  constructor
  · rintro ⟨p⟩
    refine ⟨(Equiv.sumCongr l.symm r.symm).trans p.label,
      fun i j => p.left _ _,fun i j => p.right _ _,fun i j => ?_⟩
    exact (p.edges (l.symm i) (r.symm j)).trans (by rw [h,l.apply_symm_apply,r.apply_symm_apply])
  · rintro ⟨p⟩
    exact ⟨(Equiv.sumCongr l r).trans p.label,
      fun i j => p.left _ _,fun i j => p.right _ _,fun i j =>
        (p.edges (l i) (r j)).trans (by rw [h])⟩

namespace Subfactor

theorem Depth.principal_iff {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
    [Algebra ℂ N] [Algebra ℂ M] {P : Inclusion N M} {B : Basis P} {I : Type} [Finite I]
    (D : Depth B I) {X : CentralBimodule ℂ N} (u : X ≅ B.canonical) (G : RootedGraph) :
    D.IsPrincipal G ↔ Nonempty (G.Bipartite (P.edges X)) := by
  let := D.toSystem.schur.abelian
  let := D.toSystem.rigid
  let := D.evenPart
  let := B.evenAlgebra
  let l := D.toSystem.schur.simpleEquiv.symm.trans (D.evenEquiv u)
  refine G.bipartite_congr l (D.oddEquiv u) ?_
  intro x y
  obtain ⟨i,rfl⟩ := D.toSystem.schur.simpleEquiv.surjective x
  simpa only [l,Equiv.trans_apply,Equiv.symm_apply_apply] using D.edge_eq u i y

namespace Embedding
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
    {F : Standard N} {G : Standard M} (S : Embedding F G)

/-- The definition in Calegari–Morrison–Snyder, §3. The labels and
incidence depend only on the inclusion. Vertex names and the choice of
a distinguished leaf do not enter the adjacency condition. -/
def Principal (Γ : RootedGraph) : Prop :=
  Nonempty (Γ.Bipartite (S.tracial.edges S.bimodule))

namespace Amplification
variable {S} (A : Amplification S) (h : S.HasFiniteDepth)

theorem principal_iff (Γ : RootedGraph) :
    (A.even h).IsPrincipal Γ ↔ S.Principal Γ :=
  (A.even h).principal_iff A.finite.bimoduleIso Γ

include h in
theorem index_of_graph {Γ : RootedGraph} (p : S.Principal Γ) :
    (A.jonesIndex : ℂ) = Γ.index :=
  A.graph_index h ((A.principal_iff h Γ).mpr p)

end Amplification
end Embedding
end Subfactor
end CatLib
