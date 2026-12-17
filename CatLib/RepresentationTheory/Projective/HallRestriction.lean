/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:48:43 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Coinduction
public import CatLib.RepresentationTheory.Projective.DegreeDivisibility
public import CatLib.RepresentationTheory.Projective.Nondegenerate
public import Mathlib.GroupTheory.Sylow

/-! # Restricting a nondegenerate multiplier to a Hall subgroup

See D. S. Passman, *Character Theory and Group Rings*, Lemma 2.7.
In the algebraically closed setting of EGNO we can use coinduction of
simple modules in place of the regular multiplicity argument. The
dimension divisibility actually holds for an arbitrary subgroup, with
a correction by its index.
-/

@[expose] public section
namespace CatLib.ProjectiveRep

open Module

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {ψ : G → G → kˣ}
  (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))
  (H : Subgroup G)

omit [IsAlgClosed k] [Finite G] in
include hc in
/-- Restriction of an ordinary normalized multiplier. -/
theorem restrictedCochain :
    IsSubgroupAlgebraCochain (fun _ _ _ => 1) H (fun x y => ψ x y) :=
  fun x y z => by simpa using hc.assoc () (x : G) y z

variable (hs : IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc))

include hs in
/-- For any subgroup, the square of every restricted projective degree
multiplied by the index is divisible by the subgroup order. -/
theorem card_dvd_index_mul_degree_sq {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (ρ : H → End k M) (id : ρ 1 = 1)
    (mul : ∀ a b : H, ρ a * ρ b = (ψ a b : k) • ρ (a*b)) :
    Nat.card H ∣ H.index * (finrank k M * finrank k M) := by
  let := Fintype.ofFinite G
  let A := TwistedActionAlgebra.algebra _ _ hc
  let b := TwistedActionAlgebra.basis _ _ hc
  let : FiniteDimensional k A := Module.Finite.of_basis b
  have d : finrank k A = Nat.card G := by
    rw [finrank_eq_card_basis b, Nat.card_eq_fintype_card]
    simp
  have div := finrank_dvd_degree_sq k A _ (coinducedAction ρ hc)
  rw [d, finrank_coinduced ρ hc id mul, ← H.index_mul_card, mul_mul_mul_comm,
    mul_assoc] at div
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)).mp div

include hs in
/-- Simplicity of any algebra with basis indexed by the Hall subgroup
and the multiplication table of the restricted multiplier. -/
theorem isSimpleRing_of_hall_basis (cop : Nat.Coprime (Nat.card H) H.index)
    {B : Type*} [Ring B] [Algebra k B] (b : Basis H k B)
    (one : b 1 = 1) (prod : ∀ a c : H, b a * b c = (ψ a c : k) • b (a*c)) :
    IsSimpleRing B := by
  let := Fintype.ofFinite H
  let : FiniteDimensional k B := Module.Finite.of_basis b
  let : Nontrivial B := ⟨0, b 1, (b.ne_zero 1).symm⟩
  apply isSimpleRing_of_dvd_degree_sq k B
  intro S _
  let α : B →ₐ[k] End k S := Algebra.lsmul k k S
  let ρ : H → End k S := fun g => α (b g)
  have id : ρ 1 = 1 := by simp [ρ, one]
  have mul (a c : H) : ρ a * ρ c = (ψ a c : k) • ρ (a*c) := by
    simp only [ρ, ← map_mul, prod, map_smul]
  rw [finrank_eq_card_basis b, ← Nat.card_eq_fintype_card]
  exact cop.dvd_of_dvd_mul_left (card_dvd_index_mul_degree_sq hc H hs ρ id mul)

include hs in
/-- The *same* cocycle, restricted to a subgroup of order coprime to its
index, is nondegenerate. -/
theorem nondegenerate_restrict_of_coprime (cop : Nat.Coprime (Nat.card H) H.index) :
    Nondegenerate (restrictedCochain hc H) (hc.left_unit () 1) := by
  let hc' := restrictedCochain hc H
  let h1 : ψ 1 1 = 1 := hc.left_unit () 1
  exact isSimpleRing_of_hall_basis hc H hs cop (basis hc' h1)
    (basis_one hc' h1) (basis_mul hc' h1)

end CatLib.ProjectiveRep

namespace CatLib.IsCentralType

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]

/-- Every Hall subgroup of a group of central type is of central type. -/
theorem of_coprime_index (h : IsCentralType k G) (H : Subgroup G)
    (cop : Nat.Coprime (Nat.card H) H.index) : IsCentralType k H := by
  obtain ⟨ψ, hc, hs⟩ := h
  exact (ProjectiveRep.nondegenerate_restrict_of_coprime hc H hs cop).isCentralType

/-- In particular, each Sylow subgroup is itself of central type. -/
theorem sylow (h : IsCentralType k G) {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    IsCentralType k P :=
  h.of_coprime_index P P.card_coprime_index

end CatLib.IsCentralType
