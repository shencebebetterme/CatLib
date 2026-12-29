/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.ConductorDescent
public import CatLib.Classification.RankFour.QuadraticModularCharacters
public import CatLib.Classification.RankFour.QuadraticConductorCharacter
public import CatLib.Classification.RankFour.QuarticModularCharacters
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter
public import CatLib.FusionCategory.Sphericalization.CenterActionOfTwistSymmetry

/-! # The two conductor estimates from the actual Drinfeld center

At the ribbon twist level the normalized center representation of the
spherical cover gives both estimates of Lemma 3.6. The quadratic estimate
also uses divisibility by the fundamental discriminant.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory MonoidalCategory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open CatLib.FusionCenter IntermediateField QuadraticConductor
open scoped Classical IntermediateField CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The actual center has a level on which its normalized matrices act,
with entries and Galois action in the cyclotomic field of that level. -/
def HasCenterCyclotomicAction (sd : SelfDualSimples C) : Prop :=
  letI := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  letI := fusionCategory_center ℂ (Cover sd)
  letI : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  letI := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  ∃ (N : ℕ) (_ : NeZero N), Nonempty (CenterCyclotomicAction sd N)

/-- Replacing the conductor by a divisor weakens both Fourier bounds.
For the signed term this uses gcd(c*k,4) ≤ k*gcd(c,4). -/
theorem QuadraticConductor.QuadraticConductorEstimates.of_dvd {sd : SelfDualSimples C}
    {e : Fin 4 ≃ SimpleClass C} {S : QuadraticSpectrumData sd e} {a b : ℕ}
    (bounds : QuadraticConductorEstimates S b) (pos : 0<b) (dvd : a∣b) :
    QuadraticConductorEstimates S a := by
  obtain ⟨k,rfl⟩ := dvd
  have ap := Nat.pos_of_mul_pos_right pos
  have kp := Nat.pos_of_mul_pos_left pos
  have gd : (a*k).gcd 4 ∣ a.gcd 4 * k := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (dvd_mul_right 4 k))
  have gp : 0<a.gcd 4 * k := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ap) kp
  have le : (((a*k).gcd 4:ℕ):ℝ)≤(a.gcd 4:ℝ)*k := by exact_mod_cast Nat.le_of_dvd gp gd
  have bp : (0:ℝ)<(a:ℝ)*k := by exact_mod_cast pos
  have ar : (0:ℝ)<a := by exact_mod_cast ap
  refine ⟨bounds.combined.trans ?_, bounds.signed.trans ?_⟩
  · exact div_le_div_of_nonneg_left (by norm_num) ar (by exact_mod_cast Nat.le_of_dvd pos (dvd_mul_right a k))
  · rw [Nat.cast_mul]
    apply (div_le_div_iff₀ bp ar).mpr
    calc
      _ ≤ ((a.gcd 4:ℝ)*k)*a := mul_le_mul_of_nonneg_right le ar.le
      _ = _ := by ring

/-- The quadratic and quartic conductor bounds for a rank-four category,
derived from the center representation and its cyclotomic Galois symmetry. -/
theorem conductorBounds_of_center_cyclotomic (rank : Fintype.card (SimpleClass C)=4)
    (action : ∀ sd : SelfDualSimples C, HasCenterCyclotomicAction sd) : RankFourConductorBounds C := by
  constructor
  · intro sd gap deg e hu S m large sf radical flip
    let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
    let := fusionCategory_center ℂ (Cover sd)
    let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
    let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
    obtain ⟨N,nz,⟨Q⟩⟩ := action sd
    let := nz
    have common := signedDimensionField_eq_perron_of_strict sd rank gap
    have perron := perron_mem_of_center_entries sd _ Q.entries
    obtain ⟨ξ,quad,even,act,abs⟩ := quadratic_character_of_cyclotomic
      (common ▸ deg) (by omega : 0<m) radical S.τ.toRatAlgEquiv flip
      (by rw [common]; exact adjoin_simple_le_iff.mpr perron) Q.conjugation Q.power
    exact (quadratic_estimates_of_center_congruence S hu gap deg Q.toCenterCongruenceAction ξ act).of_dvd
      (Nat.pos_of_ne_zero ξ.conductor_ne_zero) (fundamentalDiscriminant_dvd_character_conductor ξ quad even sf large abs)
  · intro sd _ _ v w A
    let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
    let := fusionCategory_center ℂ (Cover sd)
    let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
    let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
    obtain ⟨N,nz,⟨Q⟩⟩ := action sd
    let := nz
    exact quartic_estimate_of_cyclotomic_congruence sd A Q.toCenterCongruenceAction _
      (stdAddChar_one_primitive N) Q.power (perron_mem_of_center_entries sd _ Q.entries)

/-- Theorem 3.1 via the congruence representation, before the finite census. -/
theorem sphericality_and_galois_dichotomy_of_center_cyclotomic (rank : Fintype.card (SimpleClass C)=4)
    (action : ∀ sd : SelfDualSimples C, HasCenterCyclotomicAction sd) :
    let s := simpleDoubleDualIso (C := C) ℂ
    AdmitsSphericalStructure C ∧
      ((∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C) ∨
        (categoricalDimOfIso ℂ s = 5 ∧ Model.fibonacciSquared.Represents C ∧
          fusionGlobalFPDim (C := C) ℂ = (15 + 5 * Real.sqrt 5) / 2)) :=
  sphericality_and_galois_dichotomy_of_conductors rank (conductorBounds_of_center_cyclotomic rank action)

/-- Congruence and Galois symmetry give the required center action at
the canonical ribbon twist level of the spherical cover. -/
theorem hasCenterCyclotomicAction (sd : SelfDualSimples C) : HasCenterCyclotomicAction sd := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  exact ⟨_, _, ⟨CenterCyclotomicAction.canonical sd⟩⟩

/-- The two conductor estimates hold for every complex fusion category
of rank four, without an extra hypothesis on its center. -/
theorem conductorBounds (rank : Fintype.card (SimpleClass C)=4) : RankFourConductorBounds C :=
  conductorBounds_of_center_cyclotomic rank hasCenterCyclotomicAction

end CatLib.RankFour
