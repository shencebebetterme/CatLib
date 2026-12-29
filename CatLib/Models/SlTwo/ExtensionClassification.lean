/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:26:15 +08:00
-/
module

public import CatLib.Models.SlTwo.E6Extension
public import CatLib.Models.SlTwo.AlgebraGraphs
public import CatLib.Models.SlTwo.E8Extension
public import CatLib.Models.SlTwo.ExtensionGraphIso
public import CatLib.FusionCategory.Frobenius.DynkinArms

/-! # Connected étale algebras at all levels of SU(2)

The A series, the even D series, E₆ and E₈ all occur. At fixed level
the rank of the category of right modules distinguishes the isomorphism
classes of these algebras.
-/

@[expose] public section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem E8.unique (A : Mon (SU2 28)) (h : IsConnectedEtaleAlgebraObject ℂ A.X)
    (r : Nat.card (SimpleClass (RightModules A.X)) = 8) :
    Nonempty (A ≅ E8.algebra) :=
  mon_iso_of_module_rank h E8.etale (r.trans E8.rank.symm)

/-- Ranks of the A, even D, E₆ and E₈ extension diagrams at level `k`. -/
abbrev IsExtensionRank (k r : ℕ) : Prop :=
  r = k+1 ∨ (4 ≤ k ∧ 4 ∣ k ∧ r = k/2+2) ∨ (k = 10 ∧ r = 6) ∨ (k = 28 ∧ r = 8)

/-- A representative and uniqueness up to algebra isomorphism for every
allowed pair of level and rank. -/
theorem extension_classification (k r : ℕ) :
    (∃ A : Mon (SU2 k), IsConnectedEtaleAlgebraObject ℂ A.X ∧
      Nat.card (SimpleClass (RightModules A.X)) = r ∧
      ∀ B : Mon (SU2 k), IsConnectedEtaleAlgebraObject ℂ B.X →
        Nat.card (SimpleClass (RightModules B.X)) = r → Nonempty (B ≅ A)) ↔
    IsExtensionRank k r := by
  unfold IsExtensionRank
  constructor
  · rintro ⟨A,h,rank,_⟩
    obtain ⟨s,hs,_⟩ := extension_support_rank A.X h ((standard_positive k).twist_eq_id h)
    rcases hs with t|t|t|t <;> omega
  · rintro (rfl | ⟨lo,⟨N,rfl⟩,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨Mon.trivial _,isConnectedEtale_tensorUnit ℂ
        (TensorCategory.unitEndEquiv (SU2 k) ℂ).bijective,vacuum_rank k,
        fun B h e => ⟨(vacuum_unique B h e).some.symm⟩⟩
    · let := Boson.regular N
      have p : 0 < N := by omega
      rw [show 4 * N / 2 + 2 = 2 * N + 2 by omega]
      exact ⟨Mon.mk (Boson.T N),Boson.etale N p,Boson.rank N p,Boson.unique N p⟩
    · exact ⟨E6.algebra,E6.etale,E6.rank,E6.unique⟩
    · exact ⟨E8.algebra,E8.etale,E8.rank,E8.unique⟩

/-- At level ten the spin-half action on the six simple right modules
of the explicit algebra has arms with one, two, and two edges. -/
theorem E6.graph :
    ∃ (G : RootedGraph.{1}) (e : SimpleClass (RightModules E6.algebra.X) ≃ G.V),
      G.HasThreeArms 1 1 ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line 10 1 ⊙ₗ i.rep) :=
  trivalent_graph_of_rank (by decide) E6.algebra.X E6.etale.1.2 E6.etale.2 E6.rank
    fun _ => RootedGraph.e6_of_rank

/-- At level twenty-eight the eight vertices of the spin-half action
form a tree with arms of lengths one, two and four. -/
theorem E8.graph :
    ∃ (G : RootedGraph.{1}) (e : SimpleClass (RightModules E8.algebra.X) ≃ G.V),
      G.HasThreeArms 1 3 ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line 28 1 ⊙ₗ i.rep) :=
  trivalent_graph_of_rank (by decide) E8.algebra.X E8.etale.1.2 E8.etale.2 E8.rank
    fun _ => RootedGraph.e8_of_rank

namespace Boson
attribute [local instance] regular

/-- The order-two algebra gives the fork with two leaves and a third
arm of length `2N-1`. -/
theorem graph (N : ℕ) (p : 0 < N) :
    ∃ (G : RootedGraph.{1}) (e : SimpleClass (RightModules (T N)) ≃ G.V),
      G.HasThreeArms 0 (2*N-2) ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line (4*N) ⟨1,by omega⟩ ⊙ₗ i.rep) := by
  apply trivalent_graph_of_rank (by omega) (T N) (etale N p).1.2 (etale N p).2 (rank N p)
  intro G shape size
  refine RootedGraph.fork_of_rank ?_ (by omega)
  rw [show 2 * (2 * N - 2 + 3) = 4*N+2 by omega]
  exact shape

end Boson
end CatLib.SlTwo.SU2
