/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:21:50 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Centralizer
public import Mathlib.RingTheory.SimpleRing.Congr

/-! # The regular element criterion for a nondegenerate multiplier

A group element is regular for a multiplier when its projective lift
commutes with all lifts of its centralizer. If only the identity is
regular, averaging conjugates projects the twisted group algebra onto
the identity line. Translation followed by that projection detects
each coefficient. Thus every nonzero two-sided ideal contains a unit,
provided the group order is invertible in the field.

Over an algebraically closed field the reverse implication follows
from the projective matrix basis with the given multiplier.
-/

public section
namespace CatLib.ProjectiveRep

open Module

variable {G k : Type*} [Group G] [Field k] {ψ : G → G → kˣ}

section Basis

variable {B : Type*} [Ring B] [Algebra k B] (b : Basis G k B)
  (one : b 1 = 1) (prod : ∀ g h, b g * b h = (ψ g h : k) • b (g*h))

include one prod in
/-- Invertibility needs only the multiplication rule on the basis. -/
theorem isUnit_twisted_basis (g : G) : IsUnit (b g) := by
  apply isUnit_iff_exists_and_exists.mpr
  constructor
  · exact ⟨(ψ g g⁻¹ : k)⁻¹ • b g⁻¹, by
      rw [mul_smul_comm, prod, mul_inv_cancel, one, inv_smul_smul₀ (ψ _ _).ne_zero]⟩
  · exact ⟨(ψ g⁻¹ g : k)⁻¹ • b g⁻¹, by
      rw [smul_mul_assoc, prod, inv_mul_cancel, one, inv_smul_smul₀ (ψ _ _).ne_zero]⟩

variable [Fintype G]

include one prod in
/-- Right translation by a suitable element of the centralizer rescales
the sum over conjugates by a nontrivial scalar. -/
theorem sum_conjugates_eq_zero (inv : G → B) (linv : ∀ t, inv t * b t = 1)
    {g u : G} (comm : Commute u g) (ne : ψ u g ≠ ψ g u) :
    ∑ t : G, b t * b g * inv t = 0 := by
  let f (t : G) := b t * b g * inv t
  have shift (t : G) : f t * b t = b t * b g := by
    dsimp only [f]
    rw [mul_assoc, linv, mul_one]
  have ratio : (ψ g u : k) • (b u * b g) = (ψ u g : k) • (b g * b u) := by
    rw [prod, prod, comm.eq, smul_comm]
  have move (t : G) : (ψ g u : k) • f (t*u) = (ψ u g : k) • f t := by
    have unit := isUnit_twisted_basis b one prod
    apply ((unit t).mul (unit u)).mul_left_inj.mp
    have e : f (t*u) * (b t * b u) = (b t * b u) * b g := by
      rw [prod, mul_smul_comm, smul_mul_assoc, shift]
    rw [smul_mul_assoc, e, mul_assoc, ← mul_smul_comm, ratio,
      mul_smul_comm, ← mul_assoc, ← shift, smul_mul_assoc, mul_assoc]
  have eq : (ψ g u : k) • ∑ t, f t = (ψ u g : k) • ∑ t, f t := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight u) f]
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => move t
  exact (smul_eq_zero.mp (show ((ψ g u : k) - ψ u g) • ∑ t, f t = 0 by
    rw [sub_smul, eq, sub_self])).resolve_left (fun h => ne (Units.ext (sub_eq_zero.mp h).symm))

include one prod in
/-- The regular element criterion for any algebra with a normalized
twisted basis. No splitting assumption on the field is required. -/
theorem isSimpleRing_of_twisted_basis (hcard : (Nat.card G : k) ≠ 0)
    (h : ∀ g : G, g ≠ 1 → ∃ t : G, Commute t g ∧ ψ t g ≠ ψ g t) :
    IsSimpleRing B := by
  classical
  have units := isUnit_twisted_basis b one prod
  choose inv rinv linv using fun g => isUnit_iff_exists.mp (units g)
  let avg : B →ₗ[k] B :=
    { toFun := fun x => ∑ t, b t * x * inv t
      map_add' := by intros; simp only [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc,
        Finset.smul_sum] }
  have zero (g : G) (ne : g ≠ 1) : avg (b g) = 0 := by
    obtain ⟨u, comm, bad⟩ := h g ne
    exact sum_conjugates_eq_zero b one prod inv linv comm bad
  have unit : avg (b 1) = (Nat.card G : k) • (1 : B) := by
    change ∑ t, b t * b 1 * inv t = _
    simp [one, rinv, Nat.card_eq_fintype_card, ← Algebra.algebraMap_eq_smul_one]
  have coefficient (x : B) (g : G) : avg (x * b g⁻¹) =
      (b.repr x g * (ψ g g⁻¹ : k) * Nat.card G) • (1 : B) := by
    calc
      _ = avg ((∑ i, b.repr x i • b i) * b g⁻¹) := by rw [b.sum_repr]
      _ = _ := by
        rw [Finset.sum_mul, map_sum, Finset.sum_eq_single g]
        · rw [smul_mul_assoc, prod, mul_inv_cancel, map_smul, map_smul, unit,
            smul_smul, smul_smul, mul_assoc]
        · intro i _ ne
          rw [smul_mul_assoc, prod, map_smul, map_smul,
            zero _ (mt mul_inv_eq_one.mp ne), smul_zero, smul_zero]
        · simp
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨⟨0, b 1, (b.ne_zero 1).symm⟩, ?_⟩
  intro I hi
  by_cases trivial : I = ⊥
  · exact .inl trivial
  right
  obtain ⟨x, hx, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot trivial
  obtain ⟨g, hg⟩ : ∃ g, b.repr x g ≠ 0 := by
    by_contra! none
    exact nz (b.repr.injective (by ext i; simp [none]))
  have mem : avg (x * b g⁻¹) ∈ I := by
    apply I.sum_mem
    intro t _
    exact I.mul_mem_right _ (I.mul_mem_left _ (I.mul_mem_right _ hx))
  rw [coefficient, ← Algebra.algebraMap_eq_smul_one] at mem
  exact I.eq_top_of_isUnit_mem mem
    ((isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hg (ψ _ _).ne_zero) hcard)).map
      (algebraMap k B))

end Basis

variable [Finite G]
  (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))
  (hcard : (Nat.card G : k) ≠ 0)

include hcard in
/-- If the identity is the only regular element, the twisted group
algebra is simple. -/
theorem isSimpleRing_of_no_regular
    (h : ∀ g : G, g ≠ 1 → ∃ t : G, Commute t g ∧ ψ t g ≠ ψ g t) :
    IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc) := by
  let := Fintype.ofFinite G
  let a := TwistedActionAlgebra.basis _ _ hc
  let r : Unit × G ≃ G := ⟨Prod.snd, fun g => ((),g), fun _ => rfl, fun _ => rfl⟩
  apply isSimpleRing_of_twisted_basis (a.reindex r) _ _ hcard h
  · rw [Basis.reindex_apply]
    simpa [a, r] using TwistedActionAlgebra.sum_basis_one _ _ hc
  · intro i j
    simp only [Basis.reindex_apply]
    simpa [a, r] using TwistedActionAlgebra.basis_mul _ _ hc ((),i) ((),j)

variable [IsAlgClosed k]
include hcard

/-- On a simple twisted algebra over a splitting field, every
nonidentity element has a noncommuting projective partner. -/
theorem no_regular_of_isSimpleRing (hs : IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc))
    (g : G) (ne : g ≠ 1) : ∃ t : G, Commute t g ∧ ψ t g ≠ ψ g t := by
  obtain ⟨X, _, b, hb⟩ := exists_basis_of_isSimpleRing hc hs
  obtain ⟨t, ht, bad⟩ := X.exists_noncommuting_lift b hb hcard g ne
  have c : Commute t g := Subgroup.mem_centralizer_singleton_iff.mp ht
  exact ⟨t, c, fun eq => bad (show X.ρ t * X.ρ g = X.ρ g * X.ρ t by
    rw [X.ρ_mul, X.ρ_mul, c.eq, eq])⟩

/-- The regular element criterion for the given normalized multiplier. -/
theorem isSimpleRing_iff_no_regular :
    IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc) ↔
      ∀ g : G, g ≠ 1 → ∃ t : G, Commute t g ∧ ψ t g ≠ ψ g t :=
  ⟨no_regular_of_isSimpleRing hc hcard, isSimpleRing_of_no_regular hc hcard⟩

end CatLib.ProjectiveRep
