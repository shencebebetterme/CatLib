/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:59:53 +08:00
-/
module

public import CatLib.ConformalBlocks.LogarithmicResidues
public import CatLib.ModularFunctor.VacuumTorus

/-! # Additive charges, central actions and the Gauss anomaly -/

@[expose] public section
namespace CatLib.ConformalBlocks
open CategoryTheory FusionCenter ModularFunctor Multiplicative
open scoped Classical

section Central
variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (E : GroupExtension (Multiplicative ℤ) H G) (ρ : H →* (V ≃ₗ[ℂ] V))

/-- The topological multiplier condition for the positive generator is
equivalent to the exponential charge condition for every winding, including
negative windings. No finite-dimensionality of the block is needed. -/
theorem central_charge_iff (a : ℂ) :
    (∀ v, ρ (E.inl (ofAdd 1)) v = chargeMultiplier a • v) ↔
    ∀ (n : ℤ) v, ρ (E.inl (ofAdd n)) v =
      Complex.exp (n * (Real.pi * Complex.I * a)) • v := by
  let z (n : ℤ) := ρ (E.inl (ofAdd n))
  have add (m n : ℤ) (v : V) : z (m+n) v = z m (z n v) := by
    unfold z
    rw [ofAdd_add, map_mul, map_mul]
    rfl
  constructor
  · intro h n
    induction n using Int.induction_on with
    | zero =>
      intro v
      simp
    | succ n ih =>
      intro v
      change z _ v = _
      rw [add, h, ih, Int.cast_add, Int.cast_one, add_mul, one_mul, Complex.exp_add, mul_smul]
      rfl
    | pred n ih =>
      intro v
      apply (z 1).injective
      change z 1 (z _ v) = _
      rw [← add, show (1 : ℤ) + (-↑n - 1) = -↑n by omega, ih]
      change _ = ρ (E.inl (ofAdd 1)) _
      rw [h, smul_smul, chargeMultiplier, ← Complex.exp_add, Int.cast_sub, Int.cast_one]
      congr 2
      ring
  · intro h v
    simpa [chargeMultiplier] using h 1 v

/-- In local lifts of a mapping class action the multiplier of a product
is exactly the exponential belonging to its integer section defect. -/
theorem charge_section_product (a : ℂ)
    (central : ∀ v, ρ (E.inl (ofAdd 1)) v = chargeMultiplier a • v)
    (σ : E.Section) (x y : G) :
    ∃ n : ℤ, ∀ v, ρ (σ (x*y)) v =
      Complex.exp (n * (Real.pi * Complex.I * a)) • ρ (σ x) (ρ (σ y) v) := by
  obtain ⟨m,e⟩ := σ.exists_mul_eq_inl_mul_mul x y
  refine ⟨m.toAdd,fun v => ?_⟩
  rw [e, map_mul, map_mul]
  exact (central_charge_iff E ρ a).mp central m.toAdd _

end Central

/-- The additive charge can be chosen directly from the normalized surgery
anomaly. Its exponential is the ratio, independently of the square root. -/
theorem charge_of_surgery {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (δ : ℂˣ) (hδ : (δ : ℂ)^2 = ∑ i, ribbonSimpleDimensionOver ℂ r i ^ 2) :
    ∃ a : ℂ, chargeMultiplier a = positiveGaussSum ℂ r / negativeGaussSum ℂ r ∧
      ∀ b, chargeMultiplier b = positiveGaussSum ℂ r / negativeGaussSum ℂ r ↔
        ∃ m : ℤ, b - a = 2 * (m : ℂ) := by
  rw [← surgeryAnomaly_square ℂ r hm δ hδ]
  obtain ⟨a,ha⟩ := (exists_chargeMultiplier_iff _).mpr
    (pow_ne_zero 2 (surgeryAnomaly ℂ r hm δ).ne_zero)
  refine ⟨a,ha,fun b => ?_⟩
  rw [← ha, chargeMultiplier_eq_iff]

end CatLib.ConformalBlocks
