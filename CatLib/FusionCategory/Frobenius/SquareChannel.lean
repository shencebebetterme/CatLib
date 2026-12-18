/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:31:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourTwistIntegral
public import CatLib.FusionCategory.Center.DualMultiplicity

/-! # Parity of central channels in the tensor square

When the twists over a self-dual simple are fourth roots of unity, the
second generalized indicator is real by the winding-one formula. A
nontrivial source twist then forces trace zero and even multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "t" => twistScalar ℂ (R)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

theorem trace_square_phase {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) {z : ℂ} (unit : ‖z‖ = 1) (power : A ^ 2 = z • 1) :
    LinearMap.trace ℂ V A = z * conj (LinearMap.trace ℂ V A) ∧
    (LinearMap.trace ℂ V A = 0 → Even (Module.finrank ℂ V)) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have norm : ‖a‖ = 1 := by
    have e : ‖a‖ ^ 2 = 1 := by rw [← norm_pow,ha,unit]
    nlinarith [norm_nonneg a]
  have nz : a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm]; exact one_ne_zero)
  let U := a⁻¹ • A
  have invol : U * U = 1 := by
    rw [show U = a⁻¹ • A from rfl,smul_mul_assoc,mul_smul_comm,← pow_two,power,
      smul_smul,smul_smul,← pow_two,inv_pow,ha,inv_mul_cancel₀ (by rw [← ha]; exact pow_ne_zero _ nz),one_smul]
  let P := (2 : ℂ)⁻¹ • (1 + U)
  have idem : IsIdempotentElem P := by
    change P * P = P
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,invol,add_comm U 1,
      ← two_smul ℂ (1+U),smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ (by norm_num),mul_one]
  let m := Module.finrank ℂ (LinearMap.range P)
  have val : LinearMap.trace ℂ V A = a * (2 * (m : ℂ) - Module.finrank ℂ V) := by
    have e : LinearMap.trace ℂ V P = m := ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr idem).trace
    rw [show P = (2 : ℂ)⁻¹ • (1 + a⁻¹ • A) from rfl,map_smul,map_add,LinearMap.trace_one,map_smul,
      smul_eq_mul,smul_eq_mul] at e
    field_simp at e
    linear_combination e
  rw [val]
  constructor
  · rw [map_mul,map_sub,map_mul,map_ofNat,map_natCast,map_natCast,← ha,pow_two,mul_assoc,
      ← mul_assoc a (conj a),Complex.mul_conj',norm,Complex.ofReal_one,one_pow,one_mul]
  · intro zero
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)
    have e : 2 * m = Module.finrank ℂ V := by exact_mod_cast eq
    exact ⟨m,by omega⟩

theorem second_real (x : I) (sd : x.rep ≅ x.repᘁ)
    (roots : ∀ z ∈ spectrum p hs x, z^4 = 1) (b : J) :
    conj (generalizedIndicator p (R) (centerBraidingTwist_induced p) b x.rep 1 1) =
      generalizedIndicator p (R) (centerBraidingTwist_induced p) b x.rep 1 1 := by
  rw [centerWindingOneFormula p hs (R) (centerBraidingTwist_induced p),Matrix.mulVec,dotProduct,map_sum]
  let δ := fusionDualClass (C := Center C) ℂ
  let e := (fusionDualClass_involutive (C := Center C) ℂ).toPerm δ
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have mult : Module.finrank ℂ ((e j).rep.1 ⟶ x.rep) = Module.finrank ℂ (j.rep.1 ⟶ x.rep) :=
    (Linear.homCongr ℂ (Iso.refl _) sd).finrank_eq.trans (dual_restriction_multiplicity ℂ j x.rep)
  have sm : (centerNormalizedS p (R)) (e j) b = conj ((centerNormalizedS p (R)) j b) := by
    change (R).sMatrix ℂ (fusionDualClass ℂ j) b / D = conj ((R).sMatrix ℂ j b / D)
    rw [sMatrix_dual_left,map_div₀]
    simp only [map_sum,map_pow,sphericalDimension_real p hs]
  rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,Complex.star_def,sm,
    mult,show t (e j) = t j from ribbonTwist_dual (R) j,map_mul,map_mul,map_natCast]
  by_cases zero : Module.finrank ℂ (j.rep.1 ⟶ x.rep) = 0
  · simp [zero]
  have live : B x j ≠ 0 := by
    rw [← simple_hom_finrank_swap ℂ x.rep j.rep.1] at zero
    exact zero
  have root := roots (t j) (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,live⟩,rfl⟩)
  have signs : (t j)^2 = 1 ∨ (t j)^2 = -1 := sq_eq_one_iff.mp (by rw [← pow_mul]; exact root)
  rcases signs with h|h <;> simp [h]

omit [Fintype I] in
theorem second_phase (x : I) (b : J) :
    let q := generalizedIndicator p (R) (centerBraidingTwist_induced p) b x.rep 1 1
    conj q = t b * q ∧ (q = 0 → Even (Module.finrank ℂ (b.rep.1 ⟶ x.rep ⊗ x.rep))) := by
  dsimp only [generalizedIndicator,zpow_one]
  let A := (generalizedRotationUnit p (R) (centerBraidingTwist_induced p) b x.rep 1).val
  have period : A ^ 2 = (t b)⁻¹ • 1 := by
    rw [show A = _ from generalizedRotationUnit_val p (R) (centerBraidingTwist_induced p) b x.rep 1]
    exact generalizedRotationLinear_pow_simple p (R) (centerBraidingTwist_induced p) b x.rep 1
  obtain ⟨phase,parity⟩ := trace_square_phase A (by rw [norm_inv,ribbonTwist_norm_one,inv_one]) period
  have e := (Linear.homCongr ℂ (Iso.refl b.rep.1) (Iso.refl x.rep ⊗ᵢ ρ_ x.rep)).finrank_eq
  rw [← e]
  refine ⟨?_,parity⟩
  have e := congrArg (fun z => t b * z) phase
  rw [mul_inv_cancel_left₀ (centerTwistScalar_ne_zero (R) b)] at e
  exact e.symm

theorem square_channel (x : I) (sd : x.rep ≅ x.repᘁ)
    (roots : ∀ z ∈ spectrum p hs x, z^4 = 1) (b : J) (ne : t b ≠ 1) :
    Even (Module.finrank ℂ (b.rep.1 ⟶ x.rep ⊗ x.rep)) := by
  obtain ⟨phase,parity⟩ := second_phase p hs x b
  rw [second_real p hs x sd roots b] at phase
  apply parity
  by_contra nz
  exact ne ((mul_right_cancel₀ nz) (phase.symm.trans (one_mul _).symm))

end CatLib.Frobenius.Tower
