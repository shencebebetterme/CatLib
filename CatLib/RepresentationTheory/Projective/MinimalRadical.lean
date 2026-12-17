/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:05:53 +08:00
-/
module

public import CatLib.GroupTheory.CentralMinimalRadical
public import CatLib.GroupTheory.RadicalCentralizer
public import CatLib.RepresentationTheory.Projective.ScalarInertia

/-! # The radical of a minimal counterexample to EGNO 7.12.23

Each minimal normal abelian p-subgroup has centralizer exactly the
solvable radical. In particular, if all nilpotent normal subgroups are
abelian, so is the radical. This case of Howlett–Isaacs 7.3, Step 1
does not require the character correspondence of §3 of that paper.
-/

public section
namespace CatLib.IsCentralType.MinimalCounterexample

open Subgroup ProjectiveRep ProjectiveRep.Clifford Module

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
attribute [local instance] ProjectiveRep.Clifford.commutantRing

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (m : MinimalCounterexample k G)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (ne : A ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)

include m ne minimal

/-- The radical is the kernel of the conjugation action on each
minimal normal abelian p-subgroup. -/
theorem radical_eq_centralizer {p : ℕ} [Fact p.Prime] (pa : IsPGroup p A) :
    solvableRadical G = centralizer (A : Set G) := by
  obtain ⟨ψ, X, _, χ, mul, J, sj, size, core, _⟩ := m.scalar_inertia A ne minimal
  obtain ⟨n, card⟩ := IsPGroup.iff_card.mp pa
  have le : centralizer (A : Set G) ≤ J := core ▸ J.normalCore_le
  have cs := Group.isSolvable_of_isSolvable_injective (inclusion_injective le)
  exact le_antisymm (solvableRadical_le_centralizer A ne minimal pa J (size.trans card)
    le core.le) (le_solvableRadical _)

omit ne minimal [A.Normal] [IsMulCommutative A] in
/-- The case of abelian nilpotent normal subgroups. -/
theorem abelian_radical
    (hab : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → IsMulCommutative N) :
    IsMulCommutative (solvableRadical G) := by
  apply solvableRadical_isMulCommutative G hab
  intro N p normal nz _ minN prime ab pow
  let : Fact p.Prime := ⟨prime⟩
  have pa : IsPGroup p N := fun x => ⟨1, by rw [pow_one, pow]⟩
  exact (m.radical_eq_centralizer N nz minN pa).le

end CatLib.IsCentralType.MinimalCounterexample
