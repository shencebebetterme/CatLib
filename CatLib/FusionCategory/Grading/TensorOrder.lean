/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:13:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FaithfulSimple
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # Tensor order and the exponent of a grading

For a simple object `X`, use the first **positive** power containing
the tensor unit. Degree divisibility holds for every return of the unit,
without asserting that the first return divides all later ones.
See Natale, arXiv:1110.1686, Definition 3.1, Theorem 4.1 and Proposition 4.8.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The least `n + 1` with a nonzero map `𝟙_ C ⟶ X^(n + 1)`. -/
def simpleTensorOrder (X : C) [Simple X] : ℕ :=
  Nat.find (exists_tensorPower_from_unit k X) + 1

/-- The first positive return is attained and minimal among positive returns. -/
theorem simpleTensorOrder_spec (X : C) [Simple X] :
    IsLeast {n : ℕ | 0 < n ∧ ∃ f : 𝟙_ C ⟶ tensorPowerObject X n, f ≠ 0}
      (simpleTensorOrder k X) := by
  refine ⟨⟨Nat.succ_pos _, Nat.find_spec (exists_tensorPower_from_unit k X)⟩, ?_⟩
  rintro (_ | n) ⟨hn, h⟩
  · exact (Nat.lt_irrefl _ hn).elim
  · exact Nat.succ_le_succ (Nat.find_min' (exists_tensorPower_from_unit k X) h)

variable [Fintype (SimpleClass C)]
local notation "γ" => fusionUniversalGrading k C
local notation "U" => fusionUniversalGradingGroup k C

namespace FusionGrading
variable {k} {G : Type*} [Group G] (δ : FusionGrading k C G)

/-- Homogeneous tensor powers have degree `g ^ n`, including the empty power. -/
theorem tensorPower_support {g : G} {X : C} (hx : δ.component k C g X) (n : ℕ) :
    δ.component k C (g ^ n) (tensorPowerObject X n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (δ.component k C 1).prop_unit
  | succ n ih =>
    rw [pow_succ', tensorPowerObject]
    exact δ.tensor_support hx ih

/-- The order of a degree divides each `n` with `𝟙_ C` in `X ^ n`. -/
theorem orderOf_dvd_of_unit_map {g : G} {X : C} (hx : δ.component k C g X)
    {n : ℕ} {f : 𝟙_ C ⟶ tensorPowerObject X n} (hf : f ≠ 0) : orderOf g ∣ n := by
  apply orderOf_dvd_of_pow_eq_one
  let e := fusionUnitClassRepIso (C := C) k
  have h := δ.tensorPower_support hx n (fusionUnitClass k)
    ⟨e.hom ≫ f, fun h => hf ((cancel_epi e.hom).mp (by simpa using h))⟩
  exact h.symm.trans δ.degree_unit

/-- Natale 4.1(i) holds for every grading, `orderOf (deg X) ∣ ord X`. -/
theorem degree_order_dvd (X : C) [Simple X] :
    orderOf (δ.degree (SimpleClass.of X)) ∣ simpleTensorOrder k X := by
  obtain ⟨f, hf⟩ := (simpleTensorOrder_spec k X).1.2
  apply δ.orderOf_dvd_of_unit_map _ hf
  exact (δ.component k C _).prop_of_iso (SimpleClass.repOfIso X)
    ((δ.component_simple_rep _ _).mpr rfl)

end FusionGrading

/-- Natale 4.1(ii). For a faithful simple `X`, the order of the universal
grading group divides the tensor order of `X`. -/
theorem IsTensorGenerator.universalCard_dvd {X : C} [Simple X] (h : IsTensorGenerator X) :
    Nat.card U ∣ simpleTensorOrder k X := by
  rw [← orderOf_eq_card_of_zpowers_eq_top (h.zpowers_degree k)]
  exact (γ).degree_order_dvd X

/-- Natale 4.4(i). A common multiple of the simple orders kills `U(C)`,
even when the fusion rules do not commute. -/
theorem universalExponent_dvd {n : ℕ}
    (h : ∀ i : SimpleClass C, simpleTensorOrder k i.rep ∣ n) : Monoid.exponent U ∣ n := by
  apply Monoid.exponent_dvd.mpr
  intro g
  obtain ⟨i, rfl⟩ := fusionUniversalGrading_faithful k C g
  have hi := (γ).degree_order_dvd i.rep
  rw [SimpleClass.of_rep] at hi
  exact hi.trans (h i)

/-- In a braided category, a power killing the degrees of a generating
family already kills every element of `U(C)`. -/
theorem TensorGenerates.exponent_dvd [BraidedCategory C] {s : Set (SimpleClass C)}
    (h : TensorGenerates s) {n : ℕ} (kills : ∀ i ∈ s, (γ).degree i ^ n = 1) :
    Monoid.exponent U ∣ n := by
  have comm : IsMulCommutative U :=
    (fusionBasedRingData (C := C) k).faithfulGrading_isMulCommutative
      (fusionBasedRingData_isFusion k).2 (γ) (fusionUniversalGrading_faithful k C)
      (fusionClassBasis_comm k)
  apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
  intro g
  have hg : g ∈ Subgroup.closure ((γ).degree '' s) := by rw [h.closure_degrees k]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact kills i hi
  | one => exact one_pow _
  | mul x y _ _ hx hy =>
    rw [(show Commute x y from mul_comm' x y).mul_pow, hx, hy, one_mul]
  | inv x _ hx => rw [inv_pow, hx, inv_one]

/-- Natale 4.8. The exponent divides the lcm of the orders of any finite
generating family in a braided fusion category. -/
theorem TensorGenerates.exponent_dvd_lcm [BraidedCategory C] {s : Finset (SimpleClass C)}
    (h : TensorGenerates (s : Set (SimpleClass C))) :
    Monoid.exponent U ∣ s.lcm (fun i => simpleTensorOrder k i.rep) := by
  apply h.exponent_dvd k
  intro i hi
  have hd := (γ).degree_order_dvd i.rep
  rw [SimpleClass.of_rep] at hd
  exact orderOf_dvd_iff_pow_eq_one.mp (hd.trans (Finset.dvd_lcm hi))

/-- A self-dual simple satisfies `(deg X)² = 1` in every grading. -/
theorem FusionGrading.degree_sq_of_selfDual {G : Type*} [Group G] (δ : FusionGrading k C G)
    {X : C} [Simple X] (e : Xᘁ ≅ X) : δ.degree (SimpleClass.of X) ^ 2 = 1 := by
  let g := δ.degree (SimpleClass.of X)
  have hx : δ.component k C g X := (δ.component k C g).prop_of_iso (SimpleClass.repOfIso X)
    ((δ.component_simple_rep _ _).mpr rfl)
  have hd := (δ.component k C g).prop_of_iso e.symm hx
  have h := δ.tensor_support hx hd
  have ne := (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1
  let u := fusionUnitClassRepIso (C := C) k
  rw [sq]
  exact (h (fusionUnitClass k) ⟨u.hom ≫ η_ X (Xᘁ), fun he =>
    ne ((cancel_epi u.hom).mp (by simpa using he))⟩).symm.trans δ.degree_unit

/-- A faithful self-dual simple forces `|U(C)| = 1` or `|U(C)| = 2`. -/
theorem IsTensorGenerator.card_of_selfDual {X : C} [Simple X] (h : IsTensorGenerator X)
    (e : Xᘁ ≅ X) : Nat.card U = 1 ∨ Nat.card U = 2 := by
  rw [← orderOf_eq_card_of_zpowers_eq_top (h.zpowers_degree k)]
  exact (Nat.dvd_prime Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one ((γ).degree_sq_of_selfDual k e))

/-- Natale 4.8 for self-dual generators. Every universal degree squares to one. -/
theorem TensorGenerates.exponent_dvd_two [BraidedCategory C] {s : Set (SimpleClass C)}
    (h : TensorGenerates s) (sd : ∀ i ∈ s, Nonempty (i.repᘁ ≅ i.rep)) :
    Monoid.exponent U ∣ 2 := by
  apply h.exponent_dvd k
  intro i hi
  simpa only [SimpleClass.of_rep] using (γ).degree_sq_of_selfDual k (sd i hi).some

end CatLib
