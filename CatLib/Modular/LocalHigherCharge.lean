/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:00:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGauss
public import CatLib.Modular.IntegralGaussIndex

/-! # Higher Gauss sums under condensation

Ng–Schopieray–Wang, Theorem 5.8. A common cube root of the two
first charges identifies the two Galois images of the vacuum up to twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalModules A))]
    (nd : IsMugerNondegenerate C)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)
local notation "B" => branchMatrix A
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "a" => pivotalDimension ℂ r.toBraidingTwist.toPivotal A
local notation "S" => r.sMatrix ℂ
local notation "b" => ribbon ℂ A h r ht

local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r

omit [Fintype I] [Fintype J] in
/-- Every local twist occurs in the ambient category. -/
theorem local_twist_occurs (j : J) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ∃ i : I, t i = twistScalar ℂ (b) j := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  obtain ⟨i,hi⟩ := branch_support A j
  refine ⟨i,mul_right_cancel₀ hi ?_⟩
  rw [mul_comm (twistScalar ℂ (b) j)]
  exact twist_restriction ℂ A h r ht i j

theorem local_level_dvd :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ribbonTwistLevel (b) ∣ ribbonTwistLevel r := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  apply (ribbonTwistLevel_dvd_iff _ _).mpr
  intro j
  obtain ⟨i,e⟩ := local_twist_occurs A h r ht j
  rw [← e]
  exact (ribbonTwistLevel_dvd_iff _ _).mp dvd_rfl i

include nd

/-- The first identity of (5.14), for arbitrary permutations implementing
the automorphism on the two character tables. -/
theorem galois_vacuum_twist (σ : ℂ ≃+* ℂ) (π : Equiv.Perm I) (ρ : Equiv.Perm J)
    (move : ∀ i j, σ (S i j / d i) = S (π i) j / d (π i)) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    let L := (b).sMatrix ℂ
    let l := ribbonSimpleDimension (b)
    (∀ i j, σ (L i j / l i) = L (ρ i) j / l (ρ i)) →
      t (π (u)) = twistScalar ℂ (b) (ρ (fusionUnitClass ℂ)) := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  intro L l move'
  have m := r.isModular_of_isMugerNondegenerate ℂ nd
  have n := (b).isModular_of_isMugerNondegenerate ℂ (nondegenerate ℂ A h nd)
  obtain ⟨γ,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3 : ℕ))
  have nz : γ ≠ 0 := by
    intro e
    have z := multiplicativeCentralCharge_norm r m
    rw [← root,e] at z
    norm_num at z
  have x := ribbon_galois_normalized_twists r m root σ π move (u)
  have y := ribbon_galois_normalized_twists (b) n
    (root.trans (charge_restriction A h r ht nd)) σ ρ move' (fusionUnitClass ℂ)
  rw [twistScalar_vacuum_over] at x y
  exact (div_left_inj' nz).mp (x.symm.trans y)

/-- The exact scaling law in (5.14) for any inverse-power automorphism. -/
theorem integerGaussSum_restriction (n : ℤ) (σ : ℂ ≃+* ℂ)
    (inv : ∀ i : I, σ (t i) ^ n = t i) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    integerGaussSum (b) n = σ (a) / (a)^2 * integerGaussSum r n := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have m := r.isModular_of_isMugerNondegenerate ℂ nd
  have l := (b).isModular_of_isMugerNondegenerate ℂ (nondegenerate ℂ A h nd)
  obtain ⟨π,x,f⟩ := integerGaussSum_galois r m σ n inv
  obtain ⟨ρ,y,g⟩ := integerGaussSum_galois (b) l σ n (fun j => by
    obtain ⟨i,e⟩ := local_twist_occurs A h r ht j
    rw [← e,inv])
  have e := galois_vacuum_twist A h r ht nd σ π ρ x y
  have f' := f 1
  have g' := g 1
  rw [one_mul,integerGaussSum_one,e,gaussSum_restriction A h r ht nd,
    globalDimension_restriction A h r ht nd,map_mul,map_mul,map_pow] at f'
  rw [one_mul,integerGaussSum_one] at g'
  obtain ⟨x,hx,ex⟩ := algebra_dimension_positive A h r ht nd
  have nz : (a) ≠ 0 := by rw [ex]; exact Complex.ofReal_ne_zero.mpr hx.ne'
  have snz := (map_ne_zero σ).mpr nz
  rw [g',f']
  field_simp

/-- The remaining identities of Theorem 5.8 in every signed degree
coprime to the ambient twist order. -/
theorem higherCharge_restriction (n : ℤ) (cop : n.natAbs.Coprime (ribbonTwistLevel r)) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    integerGaussSum (b) n ≠ 0 ∧ higherCentralCharge (b) n = higherCentralCharge r n := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  obtain ⟨σ,inv⟩ := inverse_power_automorphism (ribbonTwistLevel_pos r) n cop
  have e := integerGaussSum_restriction A h r ht nd n σ
    (fun i => inv _ ((ribbonTwistLevel_dvd_iff _ _).mp dvd_rfl i))
  obtain ⟨x,hx,ex⟩ := algebra_dimension_positive A h r ht nd
  obtain ⟨y,hy,ey⟩ := (branch_normalization A h r ht nd).1 σ
  have pos : 0 < y / x^2 := div_pos hy (pow_pos hx 2)
  rw [ey,ex,← Complex.ofReal_pow,← Complex.ofReal_div] at e
  constructor
  · rw [e]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne')
      (integerGaussSum_ne_zero r (r.isModular_of_isMugerNondegenerate ℂ nd) n cop)
  · rw [higherCentralCharge,higherCentralCharge,e,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg pos.le,Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr pos.ne')]

end CatLib.LocalModules
