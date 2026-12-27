/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:59:46 +08:00
-/
module

public import CatLib.Modular.CharacterTranslation
public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.ModularFunctor.GradedSurgery
public import CatLib.ModularFunctor.TorusSurgery

/-! # Graded Gauss sums and the first Kirby move

For a modular category with the character twist condition, the degree
`y` part of the Gauss sum of exponent `n` vanishes unless `(c*y)^n = 1`.
In particular both blow-up sums are supported on the characteristic
degree. These results apply to arbitrary modular categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [CommGroup G]
  (r : RibbonStructure C) (hm : r.IsModular k) (γ : FusionGrading k C G)
local notation "d" => ribbonSimpleDimensionOver k r
local notation "t" => twistScalar k r

/-- A fixed-degree part of the integer Gauss sum. -/
def gaussSector (y : G) (n : ℤ) : k :=
  ∑ i, if γ.degree i = y then d i ^ 2 * t i ^ n else 0

variable [Finite G] {c : G}
  (hc : c * c = 1)
  (ht : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ) =
    (χ c : k) • 𝟙 _)

include hm ht

/-- The support condition holds for every integer power of the twist. -/
theorem gaussSector_support {y : G} {n : ℤ} (hy : gaussSector r γ y n ≠ 0) :
    (c * y) ^ n = 1 := by
  apply (CommGroup.forall_apply_eq_apply_iff G (M := k)).mp
  intro χ
  rw [map_one]
  by_contra hn
  let nd := r.isMugerNondegenerate_of_isModular k hm
  apply hy
  refine fiber_eq_zero_of_perm (γ.characterTranslate nd χ)
    (γ.characterTranslate_degree nd χ r ht) (F := fun i => d i ^ 2 * t i ^ n)
    (y := y) (a := (χ ((c * y) ^ n) : k)) (fun h => hn (Units.ext h)) ?_
  rintro i rfl
  rw [γ.characterTranslate_dimension_sq nd χ r, γ.characterTranslate_twist nd χ r ht,
    map_zpow, map_mul, Units.val_zpow_eq_zpow_val, Units.val_mul, mul_zpow]
  ring

include hc

/-- At a positive or negative blow-up, only the characteristic degree survives. -/
theorem gaussSector_zero {y : G} (hy : y ≠ c) (ε : ℤˣ) : gaussSector r γ y ε = 0 := by
  by_contra hn
  have h := gaussSector_support r hm γ ht hn
  have eq : c * y = 1 := by
    rcases Int.units_eq_one_or ε with e|e <;>
      simpa only [e, Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, inv_eq_one] using h
  exact hy (mul_left_cancel (eq.trans hc.symm))

/-- The full Gauss factors are obtained on the one surviving sector. -/
theorem gaussSector_eq (ε : ℤˣ) :
    gaussSector r γ c ε = integerGaussSumOver k r ε := by
  let := Fintype.ofFinite G
  have all : ∑ y, gaussSector r γ y ε = integerGaussSumOver k r ε := by
    simp only [gaussSector, integerGaussSumOver]
    rw [Finset.sum_comm]
    simp
  rw [← all, Finset.sum_eq_single c]
  · intro y _ hy
    exact gaussSector_zero r hm γ hc ht hy ε
  · simp

/-- The two surviving sectors are the positive and negative Gauss sums. -/
theorem gaussSector_factors :
    gaussSector r γ c 1 = positiveGaussSum k r ∧
      gaussSector r γ c (-1) = negativeGaussSum k r :=
  ⟨(gaussSector_eq r hm γ hc ht 1).trans (integerGaussSumOver_one k r),
    (gaussSector_eq r hm γ hc ht (-1)).trans (integerGaussSumOver_neg_one k r)⟩

/-- In particular both refined Kirby normalizations are nonzero. -/
theorem gaussSector_ne_zero :
    gaussSector r γ c 1 ≠ 0 ∧ gaussSector r γ c (-1) ≠ 0 := by
  obtain ⟨pos, neg⟩ := gaussSector_factors r hm γ hc ht
  rw [pos, neg, ← mul_ne_zero_iff, positive_mul_negativeGaussSum k r hm]
  exact ribbonGlobalDimension_ne_zero_over k r hm

/-- Both signs of the stabilization preserve the normalized value. -/
theorem graded_blowup (D : kˣ)
    (hD : (D : k) ^ 2 = ∑ i, d i ^ 2) (n : ℕ) (σ : ℤ) (v : k) :
    let a := surgeryAnomaly k r hm D
    surgeryScalar D a (n+1) (σ-1) (v * gaussSector r γ c 1) = surgeryScalar D a n σ v ∧
    surgeryScalar D a (n+1) (σ+1) (v * gaussSector r γ c (-1)) = surgeryScalar D a n σ v := by
  obtain ⟨pos, neg⟩ := gaussSector_factors r hm γ hc ht
  rw [pos, neg]
  exact surgeryScalar_blowup k r hm D hD n σ v

end CatLib.ModularFunctor.GradedSurgery
