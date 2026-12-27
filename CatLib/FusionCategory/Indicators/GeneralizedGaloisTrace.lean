/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:33:26 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.WindingArithmetic
public import CatLib.FusionCategory.Indicators.GeneralizedIndicator
public import CatLib.NumberTheory.CyclotomicPowers

/-! # Galois powers of actual generalized rotations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter IntermediateField
open scoped ComplexConjugate IntermediateField

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (i : SimpleClass (Center C)) (V : C) (m : ℕ)
local notation "R" => generalizedRotationUnit p r ht i V m
local notation "ν" => generalizedIndicator p r ht i V m

/-- A full cycle of the central rotation is one inverse twist. Its finite
period therefore divides the degree times any twist period. -/
theorem generalizedRotationUnit_pow_period {N : ℕ} (period : twistScalar ℂ r i ^ N=1) :
    R^((m+1)*N)=1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one,generalizedRotationUnit_val,pow_mul,
    generalizedRotationLinear_pow_simple p r ht i V m,smul_pow,one_pow,inv_pow,period,inv_one,one_smul]

/-- Every winding is killed by the same product of the degree and twist period. -/
theorem generalizedRotationUnit_zpow_period (l : ℤ) {N : ℕ} (period : twistScalar ℂ r i ^ N = 1) :
    (R ^ l) ^ ((m+1)*N) = 1 := by
  rw [← zpow_natCast (R^l), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    generalizedRotationUnit_pow_period p r ht i V m period, one_zpow]

/-- Integrality follows before descending the field of the trace. -/
theorem generalizedIndicator_isIntegral (l : ℤ) {N : ℕ} [NeZero N] (period : twistScalar ℂ r i ^ N = 1) :
    IsIntegral ℤ (ν l) := by
  let M := (m+1)*N
  have : NeZero M := ⟨(Nat.mul_pos (Nat.succ_pos m) (NeZero.pos N)).ne'⟩
  have h : (R ^ l).val ^ M = 1 := by
    simpa using congrArg Units.val (generalizedRotationUnit_zpow_period p r ht i V m l period)
  simpa only [pow_one, generalizedIndicator] using (finite_order_trace_pow_integral _ h 1).1

/-- Complex conjugation exchanges opposite windings. -/
theorem generalizedIndicator_conj (l : ℤ) {N : ℕ} [NeZero N] (period : twistScalar ℂ r i ^ N = 1) :
    conj (ν l) = ν (-l) := by
  let M := (m+1)*N
  have pos : 0 < M := Nat.mul_pos (Nat.succ_pos m) (NeZero.pos N)
  have : NeZero M := ⟨pos.ne'⟩
  have full : (R ^ l) ^ M = 1 := generalizedRotationUnit_zpow_period p r ht i V m l period
  have h : (R ^ l).val ^ M = 1 := by simpa using congrArg Units.val full
  have inv : (R ^ l) ^ (M-1) = (R ^ l)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel pos, full]
  simpa only [generalizedIndicator, zpow_neg, pow_one, ← Units.val_pow_eq_pow_val, inv]
    using finite_order_trace_conj _ h (show 1 + (M-1) = M by omega)

/-- A Galois automorphism raising the N-th roots to their a-th powers
multiplies any winding by a when the indicator lies in the N-th cyclotomic
field and a is coprime to the degree times N. -/
theorem generalizedIndicator_galois_mul (l : ℤ) {N a : ℕ} [NeZero N]
    (period : twistScalar ℂ r i^N=1) (cop : ((m+1)*N).Coprime a)
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ N) (σ : ℂ ≃ₐ[ℚ] ℂ) (power : σ ζ=ζ^a)
    (mem : ν l ∈ ℚ⟮ζ⟯) : σ (ν l) = ν (l*(a:ℤ)) := by
  let M := (m+1)*N
  have pos : 0<M := Nat.mul_pos (Nat.succ_pos _) (NeZero.pos N)
  let : NeZero M := ⟨pos.ne'⟩
  obtain ⟨τ,exp⟩ := CyclotomicProjection.power_automorphism pos cop
  have same : σ ζ = τ ζ :=
    power.trans (exp ζ (by dsimp [M]; rw [Nat.mul_comm,pow_mul,prim.pow_eq_one,one_pow])).symm
  have inv : (R ^ l) ^ M = 1 := generalizedRotationUnit_zpow_period p r ht i V m l period
  let ω := Complex.exp (2*Real.pi*Complex.I/M)
  have root : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp _ pos.ne'
  have galois := galois_finite_order_trace_pow (R^l).val
    (show (R^l).val^M=1 from by simpa using congrArg Units.val inv) root τ a 1 (exp ω root.pow_eq_one)
  change σ (ν l) = _
  calc
    _ = τ (ν l) := algEquiv_eq_on_adjoin_simple same mem
    _ = _ := by simpa only [generalizedIndicator,zpow_mul,zpow_natCast,pow_one,one_mul,Units.val_pow_eq_pow_val] using galois

/-- The trace of inverse winding transforms by the prescribed power. Its
field of values can be smaller than the field of eigenvalues of the rotation. -/
theorem generalizedIndicator_galois_inverse_one {N a : ℕ} [NeZero N]
    (period : twistScalar ℂ r i^N=1) (cop : ((m+1)*N).Coprime a)
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ N) (σ : ℂ ≃ₐ[ℚ] ℂ) (power : σ ζ=ζ^a)
    (mem : ν (-1) ∈ ℚ⟮ζ⟯) : σ (ν (-1)) = ν (-(a:ℤ)) := by
  simpa only [neg_one_mul] using generalizedIndicator_galois_mul p r ht i V m (-1) period cop prim σ power mem

end CatLib
