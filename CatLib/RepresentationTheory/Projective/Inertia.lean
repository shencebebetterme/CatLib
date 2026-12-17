/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:31:52 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CliffordCentralizer
public import CatLib.RepresentationTheory.Projective.CliffordModule
public import CatLib.RepresentationTheory.Projective.HomogeneousSchur

/-! # Projective Clifford reduction for groups of central type

For every normal subgroup `N` of a group of central type, the inertia
quotient `I/N` of a simple module for the twisted algebra of `N` is itself
of central type. Its index in `G/N` times the square of the simple degree
is `|N|`. This is the reduction used by Liebler and Yellen, *In search of
nonsolvable groups of central type*, Pacific J. Math. 82 (1979), §2, in
the quotient convention of EGNO 7.12.23.

We work with the self-intertwiners of the coinduced representation. The
support of their coset grading gives the inertia quotient directly. Left
translations put the derived group of the centralizer inside inertia.
When `N` is perfect, the entire centralizer acts.
-/

public section
namespace CatLib

open Module Subgroup ProjectiveRep ProjectiveRep.Clifford

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] Clifford.commutantRing

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]

/-- The rank computation for the particular coinduced representation.
This version keeps the support available for computations with scalars. -/
theorem ProjectiveRep.Clifford.support_formula {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)]
    {ψ : G → G → kˣ} {hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ)}
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] (ρ : N → End k M)
    [Nontrivial (coinduced ψ ρ)] (hs : IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc))
    (unit : ρ 1 = 1) (mul : ∀ a b : N, ρ a * ρ b = (ψ a b : k) • ρ (a*b))
    (irr : ∀ U : Submodule k M, (∀ v ∈ U, ∀ a, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤) :
    Nat.card N = (divisionGrading (hc := hc) irr).support.index * finrank k M ^ 2 := by
  let W := coinduced ψ ρ
  let d := finrank k M
  have index : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have size : finrank k W = N.index * d := finrank_coinduced ρ hc unit mul
  let D := divisionGrading (hc := hc) irr
  obtain ⟨_, rank⟩ := coinduced_rank hc ρ hs
  have hi : D.support.index * Nat.card D.support = N.index := D.support.index_mul_card
  change Nat.card G * finrank k (commutant (coinducedShift ρ hc)) =
    finrank k W * finrank k W at rank
  rw [← D.card_support, size, ← N.card_mul_index] at rank
  change Nat.card N = D.support.index * d ^ 2
  apply Nat.eq_of_mul_eq_mul_right (mul_pos index (Nat.card_pos (α := D.support)))
  calc
    _ = N.index * d * (N.index * d) := by rw [← rank]; ac_rfl
    _ = _ := by rw [pow_two, ← hi]; ac_rfl

/-- The twisted Clifford correspondence at the level of groups and
degrees. We record the inertia group as a subgroup of the quotient. -/
theorem IsCentralType.exists_inertia (h : IsCentralType k G) (N : Subgroup G) [N.Normal] :
    ∃ (I : Subgroup (G ⧸ N)) (d : ℕ), IsCentralType k I ∧ 0 < d ∧
      Nat.card N = I.index * d^2 ∧
      (Group.IsPerfect N → centralizer (N : Set G) ≤ I.comap (QuotientGroup.mk' N)) ∧
      commutator (centralizer (N : Set G)) ≤
        (I.comap (QuotientGroup.mk' N)).subgroupOf (centralizer (N : Set G)) := by
  obtain ⟨ψ, hc, hs⟩ := h
  obtain ⟨M, _, _, _, _, ρ, unit, mul, irr⟩ := exists_irreducible hc N
  let := Fintype.ofFinite (G ⧸ N)
  let W := coinduced ψ ρ
  let d := finrank k M
  have pos : 0 < d := finrank_pos
  have index : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have size : finrank k W = N.index * d := finrank_coinduced ρ hc unit mul
  let : Nontrivial W := Module.nontrivial_of_finrank_pos
    (show 0 < finrank k W by rw [size]; exact mul_pos index pos)
  let D := divisionGrading (hc := hc) irr
  have := (coinduced_rank hc ρ hs).1
  have inside (z : G) (hz : z ∈ centralizer (N : Set G)) (symm : ∀ a : N, ψ z a = ψ a z) :
      z ∈ D.support.comap (QuotientGroup.mk' N) := by
    change QuotientGroup.mk' N z ∈ D.support
    apply inv_mem_iff.mp
    exact ⟨centralShift (ρ := ρ) hc hz symm, centralShift_grade hc hz symm,
      centralShift_ne_zero hc hz symm⟩
  refine ⟨D.support, d, D.centralType, pos, ?_, ?_, ?_⟩
  · exact support_formula ρ hs unit mul irr
  · exact fun _ z hz => inside z hz (commutes_perfect hc hz)
  · exact fun z hz => inside z z.property (commutes_derived hc hz)

end CatLib
