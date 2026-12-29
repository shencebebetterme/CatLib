/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:28:51 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Weak
public import CatLib.Classification.RankFive.PerfectIntegrality
public import CatLib.Classification.RankFive.FixedSimples

/-!
# Strictly weakly integral fusion categories of rank five

The integral subcategory contains the constituents of every product with
the dual. This excludes a perfect category by generation. The prime
stabilizer and near-group alternatives then reduce to a moving pair.
See S. Palcoux, *Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §9.1, pp. 17–18.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)
    (wi : IsWeaklyIntegralFusion (C := C) ℂ) (ni : ¬ IsIntegralFusion (C := C) ℂ)
local notation "I" => SimpleClass C
local notation "U" => fusionUnitClass (C := C) ℂ
local notation "P" => invertibles ℂ C

include rank ni in
/-- The order of the group of invertibles is positive and strictly below
the rank in every nonintegral case. -/
theorem nonintegral_orders :
    0 < Nat.card (Skeleton C)ˣ ∧ Nat.card (Skeleton C)ˣ < 5 := by
  rw [← pointed_order (C := C),← rank]
  refine ⟨Fintype.card_pos_iff.mpr ⟨⟨U,(P).unit⟩⟩,
    Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_⟩
  intro full
  apply ni
  apply integral_of_pointed
  intro X hx
  obtain ⟨i,eq⟩ := full (SimpleClass.of X)
  have inv : IsTensorInvertible i.val.rep := i.property
  rw [eq] at inv
  exact inv.of_iso (SimpleClass.repOfIso X)

include rank wi ni in
/-- There are between two and four invertible objects. -/
theorem strict_weak_orders :
    Nat.card (Skeleton C)ˣ = 2 ∨ Nat.card (Skeleton C)ˣ = 3 ∨ Nat.card (Skeleton C)ˣ = 4 := by
  have not_one : Nat.card (Skeleton C)ˣ ≠ 1 := fun eq =>
    ni (integral_of_perfect_weak rank wi (Nat.card_eq_one_iff_unique.mp eq).1)
  have bounds := nonintegral_orders rank ni
  omega

include rank in
/-- In order two nonintegrality forces the action on the three
noninvertibles to have a moving pair. -/
theorem involution_orbit_of_two (pu : IsPseudoUnitary C)
    (unitOrder : Nat.card (Skeleton C)ˣ = 2) (nonintegral : ¬ IsIntegralFusion (C := C) ℂ) :
    Nonempty (InvolutionOrbit C) := by
  apply InvolutionOrbit.of_not_fixed rank unitOrder
  intro fix
  exact nonintegral (integral_of_fixed_prime rank pu Nat.prime_two unitOrder fix).1

include rank wi ni in
/-- The two strictly weakly integral possibilities. The argument requires
neither a braiding nor a choice of spherical structure. -/
theorem strict_weak_rule :
    Relabels (categoryRule ℂ C) (table .su2Level4) ∨
    Relabels (categoryRule ℂ C) (table .lpr12) := by
  have pu := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral wi
  rcases strict_weak_orders rank wi ni with two|three|four
  · obtain ⟨o⟩ := involution_orbit_of_two rank pu two ni
    exact o.weak_rule wi ni
  · exact (ni (integral_of_fixed_prime rank pu Nat.prime_three three
      (fixed_three rank three)).1).elim
  · exact (ni (integral_of_weak_four rank four wi)).elim

end CatLib.RankFive
