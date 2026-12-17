/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:57:58 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.AbelianCriterion
public import CatLib.RepresentationTheory.Projective.HallRadical
public import CatLib.RepresentationTheory.Projective.HallRestriction

/-! # Restriction to an abelian Hall subgroup of a perfect component

In the quotient convention of EGNO 7.12.23, a perfect component may
inherit a multiplier. For an abelian Hall subgroup of order coprime to
the outer automorphism group this multiplier must restrict
nondegenerately. This excludes all such components whose Hall subgroup
has nonsquare order, and those with trivial restricted multiplier.

Compare R. A. Liebler and J. E. Yellen, *In search of nonsolvable groups
of central type*, Pacific J. Math. 82 (1979), Theorem 2.1.
-/

public section
namespace CatLib

open Module Subgroup ProjectiveRep

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k G : Type*} [Field k] [Group G] [Finite G]

namespace ProjectiveRep

variable {ψ : G → G → kˣ} (X : ProjectiveRep ψ) [Nontrivial X.V]
  (b : Basis G k (End k X.V)) (hb : ∀ g, b g = X.ρ g) (card : (Nat.card G : k) ≠ 0)
  (E : Subgroup G) [Group.IsPerfect E]
  (conj : ∀ y : G, E.map (MulAut.conj y) = E ∨ Disjoint E (E.map (MulAut.conj y)))
  (P : Subgroup E) [IsMulCommutative P]
  (cop : Nat.Coprime (Nat.card P) P.index)
  (out : Nat.Coprime (Nat.card P) (MulAut.conj (G := E)).range.index)

include hb card conj cop out

/-- Nontrivial elements of the abelian Hall subgroup admit a partner
within that subgroup having a nontrivial scalar commutator. -/
theorem abelian_component_partner (x : P) (hx : x ≠ 1) :
    ∃ a : P, commutatorScalar ψ a.val x.val ≠ 1 := by
  by_contra! rad
  have hn : (x.val : G) ≠ 1 := fun e => hx (Subtype.ext (Subtype.ext e))
  obtain ⟨y, hy, bad⟩ := X.exists_noncommuting_lift b hb card _ hn
  have comm : Commute y (x.val : G) := mem_centralizer_singleton_iff.mp hy
  apply bad
  refine X.commute_of_hall_radical E P x cop out rad ?_ comm
  apply mem_normalizer_iff_map_conj_eq.mpr
  exact (conj y).resolve_right fun dis => hn (Subgroup.disjoint_def.mp dis x.val.property
    ⟨_, x.val.property, mul_inv_eq_iff_eq_mul.mpr comm.eq⟩)

/-- The restricted projective commutator separates all degrees. -/
theorem abelian_component_separates (i j : P) (hne : i ≠ j) :
    ∃ a : P, commutatorScalar ψ a.val i.val ≠ commutatorScalar ψ a.val j.val := by
  let x := i * j⁻¹
  obtain ⟨a, ha⟩ := X.abelian_component_partner b hb card E conj P cop out x
    (mt mul_inv_eq_one.mp hne)
  have comm (t : P) : Commute (t.val : G) (a.val : G) :=
    congrArg (fun u : P => (u.val : G)) (mul_comm' t a)
  refine ⟨a, fun e => ha ?_⟩
  have f : commutatorScalar ψ (x*j : P).val a.val =
      commutatorScalar ψ x.val a.val * commutatorScalar ψ j.val a.val :=
    X.commutatorScalar_mul (comm x) (comm j)
  rw [show x*j = i by simp [x], commutatorScalar_swap ψ _ (a.val : G), e,
    ← commutatorScalar_swap] at f
  have h1 : commutatorScalar ψ x.val a.val = 1 :=
    mul_right_cancel (f.symm.trans (one_mul _).symm)
  rw [commutatorScalar_swap, h1, inv_one]

/-- The specific multiplier of the projective basis restricts
nondegenerately. -/
theorem nondegenerate_abelian_component [IsAlgClosed k] :
    ∃ (hc : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P (fun i j => ψ i.val j.val))
      (h1 : ψ 1 1 = 1), Nondegenerate hc h1 := by
  let θ : P → P → kˣ := fun i j => ψ i.val j.val
  have hc : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P θ := by
    intro i j l
    rw [one_mul]
    exact X.multiplier_assoc i.val j.val l.val
  have h1 : ψ 1 1 = 1 := by
    apply Units.ext
    apply smul_left_injective k (one_ne_zero : (1 : End k X.V) ≠ 0)
    simpa using (X.ρ_mul 1 1).symm
  let := Fintype.ofFinite P
  refine ⟨hc, h1, ?_⟩
  exact isSimpleRing_of_separates (basis hc h1) (basis_one hc h1) (basis_mul hc h1)
    (X.abelian_component_separates b hb card E conj P cop out)

end ProjectiveRep

namespace IsCentralType

variable [IsAlgClosed k]

/-- The abelian Hall subgroup itself has central type. The component
need only have trivial intersection with all distinct conjugates. -/
theorem abelian_hall_component (h : IsCentralType k G)
    (E : Subgroup G) [Group.IsPerfect E]
    (conj : ∀ y : G, E.map (MulAut.conj y) = E ∨ Disjoint E (E.map (MulAut.conj y)))
    (P : Subgroup E) [IsMulCommutative P] (cop : Nat.Coprime (Nat.card P) P.index)
    (out : Nat.Coprime (Nat.card P) (MulAut.conj (G := E)).range.index) :
    IsCentralType k P := by
  obtain ⟨ψ, X, _, b, hb⟩ := h.exists_projective_basis
  obtain ⟨hc, h1, hs⟩ := X.nondegenerate_abelian_component b hb h.card_ne_zero_in_field
    E conj P cop out
  exact hs.isCentralType

/-- In a perfect normal subgroup, abelian Sylow subgroups at primes
absent from the outer automorphism group have central type. -/
theorem abelian_sylow_perfect_normal (h : IsCentralType k G)
    (E : Subgroup G) [E.Normal] [Group.IsPerfect E] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p E) [IsMulCommutative P] (out : ¬ p ∣ (MulAut.conj (G := E)).range.index) :
    IsCentralType k P := by
  apply h.abelian_hall_component E (fun g => .inl (Subgroup.Normal.map_conj_eq E g))
    P P.card_coprime_index
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp P.2
  exact hm.symm ▸ (hp.out.coprime_pow_of_not_dvd out).symm

/-- Exclusion of a nonabelian simple normal subgroup with a nonsquare
abelian Sylow subgroup at a prime absent from its outer automorphism group. -/
theorem excludes_nonsquare_simple_normal (h : IsCentralType k G)
    (E : Subgroup G) [E.Normal] [IsSimpleGroup E] (nonab : ¬ IsMulCommutative E)
    {p : ℕ} [Fact p.Prime] (P : Sylow p E) [IsMulCommutative P]
    (nonsquare : ¬ IsSquare (Nat.card P)) (out : ¬ p ∣ (MulAut.conj (G := E)).range.index) :
    False := by
  let : Group.IsPerfect E := Group.isPerfect_def.mpr
    ((inferInstance : (commutator E).Normal).eq_bot_or_eq_top.resolve_left
      (fun eq => nonab ((commutator_eq_bot_iff E).mp eq)))
  exact nonsquare (h.abelian_sylow_perfect_normal E P out).card_isSquare

end IsCentralType
end CatLib
