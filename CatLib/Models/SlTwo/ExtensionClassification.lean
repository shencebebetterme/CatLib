/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:26:15 +08:00
-/
module

public import CatLib.Models.SlTwo.E6Extension
public import CatLib.FusionCategory.Frobenius.DynkinArms

/-! # Classification by level and module rank outside E₈

The A series, the even D series and E₆ all occur. At the corresponding
level and rank each connected étale algebra is isomorphic as an algebra
to the representative constructed here. At level 28 the only rank
left out of this statement is eight.
-/

@[expose] public section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A representative and uniqueness up to algebra isomorphism, with
precisely one exceptional pair of level and rank omitted. -/
theorem extension_classification (k r : ℕ) (other : k ≠ 28 ∨ r ≠ 8) :
    (∃ A : Mon (SU2 k), IsConnectedEtaleAlgebraObject ℂ A.X ∧
      Nat.card (SimpleClass (RightModules A.X)) = r ∧
      ∀ B : Mon (SU2 k), IsConnectedEtaleAlgebraObject ℂ B.X →
        Nat.card (SimpleClass (RightModules B.X)) = r → Nonempty (B ≅ A)) ↔
       r=k+1 ∨ (4≤k ∧ 4 ∣ k ∧ r=k/2+2) ∨ (k=10 ∧ r=6) := by
  constructor
  · rintro ⟨A,h,rank,_⟩
    obtain ⟨s,hs,_⟩ := extension_support_rank A.X h ((standard_positive k).twist_eq_id h)
    rcases hs with t|t|t|t <;> omega
  · rintro (rfl | ⟨lo,⟨N,rfl⟩,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨Mon.trivial _,isConnectedEtale_tensorUnit ℂ
        (TensorCategory.unitEndEquiv (SU2 k) ℂ).bijective,vacuum_rank k,
        fun B h e => ⟨(vacuum_unique B h e).some.symm⟩⟩
    · let := Boson.regular N
      have p : 0 < N := by omega
      rw [show 4 * N / 2 + 2 = 2 * N + 2 by omega]
      exact ⟨Mon.mk (Boson.T N),Boson.etale N p,Boson.rank N p,Boson.unique N p⟩
    · exact ⟨E6.algebra,E6.etale,E6.rank,E6.unique⟩

/-- At level ten the spin-half action on the six simple right modules
of the explicit algebra has arms with one, two, and two edges. -/
theorem E6.graph :
    ∃ (G : RootedGraph.{1}) (e : SimpleClass (RightModules E6.algebra.X) ≃ G.V),
      G.HasThreeArms 1 1 ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line 10 1 ⊙ₗ i.rep) := by
  obtain ⟨G,e,h,adj⟩ := extension_graph (by decide) E6.algebra.X
    ((standard_positive 10).twist_eq_id E6.etale) E6.etale
  have card := (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact ⟨G,e,RootedGraph.e6_of_rank h.shape (card.symm.trans E6.rank),adj⟩

namespace Boson
attribute [local instance] regular

/-- The order-two algebra gives the fork with two leaves and a third
arm of length `2N-1`. -/
theorem graph (N : ℕ) (p : 0 < N) :
    ∃ (G : RootedGraph.{1}) (e : SimpleClass (RightModules (T N)) ≃ G.V),
      G.HasThreeArms 0 (2*N-2) ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line (4*N) ⟨1,by omega⟩ ⊙ₗ i.rep) := by
  obtain ⟨G,e,h,adj⟩ := extension_graph (by omega) (T N)
    ((standard_positive _).twist_eq_id (etale N p)) (etale N p)
  have card := (Nat.card_congr e).trans Nat.card_eq_fintype_card
  have r := rank N p
  refine ⟨G,e,RootedGraph.fork_of_rank ?_ (by omega),adj⟩
  rw [show 2 * (2 * N - 2 + 3) = 4*N+2 by omega]
  exact h.shape

end Boson
end CatLib.SlTwo.SU2
