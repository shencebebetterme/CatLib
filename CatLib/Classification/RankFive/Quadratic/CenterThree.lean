/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:33:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.InductionRows
public import CatLib.Classification.RankFive.Quadratic.ThreeMoments
public import CatLib.Classification.RankFive.Indicators

/-! # Twist moments of the restriction row at codegree three -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

open FusionCenter
attribute [local instance] centerRigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep:ℂ))
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
variable {χ ψ ξ : GrothendieckRing C →+* ℂ}
local notation "L" => SimpleClass (Center C)
local notation "A" => characterLabel p hs
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "M" => centerNormalizedS p (r)
local notation "t" => twistScalar ℂ (r)

/-- The character row on restrictions of simple central objects. -/
def restrictedRow (ρ : R) (j : L) := ρ (of j.rep.1)

namespace restrictedRow
local notation "b" => restrictedRow

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem real (ix : isIntegralRow χ) (j : L) : conj (b χ j) = b χ j := by
  obtain ⟨z,hz⟩ := integral_eval ix j.rep.1
  rw [restrictedRow,hz,map_intCast]

theorem twist (ρ : R) : t (A ρ) = 1 := (characterLabel_spec p hs ρ).1

theorem matrix (ρ : R) (j : L) :
    b ρ j = dualCodegree ρ * M (A ρ) j := by
  rw [(characterLabel_spec p hs ρ).2.2 j]
  have nz : dualCodegree ρ ≠ 0 := fun e => (dualCodegree_positive ρ).ne' (congrArg Complex.re e)
  exact (mul_div_cancel₀ _ nz).symm

omit [Fintype L] in
theorem matrix_swap (i j : L) : M i j = M j i :=
  congrArg (· / _) (sMatrix_swap (r) i j)

include hs p in
theorem orthogonal (ix : isIntegralRow χ) (hx : dualCodegree χ = 3) (ψ : R) :
    ∑ i : L, b χ i * b ψ i = if χ = ψ then 9 else 0 := by
  have h := congrArg (fun U : Matrix L L ℂ => U (A χ) (A ψ))
    (centerNormalizedS_unitary p hs (r) (centerBraidingTwist_induced p))
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq] at h
  calc
    _ = 3 * dualCodegree ψ * (∑ i : L, conj (M i (A χ)) * M i (A ψ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← real ix i,matrix p hs χ,matrix p hs ψ,matrix_swap p hs (A χ),
        matrix_swap p hs (A ψ),hx,map_mul,map_ofNat]
      ring
    _ = _ := by
      rw [h]
      split
      · rename_i e
        rw [← e,hx]
        norm_num
      · exact mul_zero _

theorem first (hx : dualCodegree χ = 3) (ψ : R) :
    ∑ i : L, b χ i * b ψ i * (t i)⁻¹ = dualCodegree ψ * b χ (A ψ) := by
  have h := congrArg (fun U : Matrix L L ℂ => U (A χ) (A ψ))
    (centerNormalizedS_twistRelation p hs (r) (centerBraidingTwist_induced p))
  rw [Matrix.mul_apply] at h
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,twist p hs,one_mul,mul_one] at h
  calc
    _ = 3 * dualCodegree ψ * (∑ i : L, M (A χ) i * (t i)⁻¹ * M i (A ψ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matrix p hs χ,matrix p hs ψ,matrix_swap p hs (A ψ),hx]
      ring
    _ = _ := by rw [h,matrix p hs χ,hx]; ring

theorem second (rank : Fintype.card I = 5)
    (ix : isIntegralRow χ) (hx : dualCodegree χ = 3) (ψ : R) :
    ∑ i : L, b χ i * b ψ i * (t i)^2 = dualCodegree ψ * b χ (A ψ) := by
  have h := odd_codegree_twist_two rank p hs (r) (centerBraidingTwist_induced p)
    χ (f:=3) (by simpa using hx) (by decide) ix (A χ)
    (twist p hs χ) (characterLabel_spec p hs χ).2.2 (A ψ) (twist p hs ψ)
  calc
    _ = 3 * dualCodegree ψ * (∑ i : L, M (A ψ) i * (t i)^2 * M i (A χ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matrix p hs χ,matrix p hs ψ,matrix_swap p hs (A χ),hx]
      ring
    _ = _ := by rw [h,matrix_swap p hs (A ψ),matrix p hs χ,hx]; ring

end restrictedRow

namespace restrictedRow
local notation "b" => restrictedRow

variable [Fintype (GrothendieckRing C →+* ℂ)]

theorem single (rank : Fintype.card I = 5) (ix : isIntegralRow χ)
    (hx : dualCodegree χ = 3) :
    9 * (∑ ρ : R, (b χ (A ρ)).re ^ 2) ≤ 27 + 18 * (b χ (A χ)).re := by
  have n : ∑ i : L, b χ i ^ 2 = ((9:ℝ):ℂ) := by
    simp only [pow_two,orthogonal p hs ix hx χ,ite_true,Complex.ofReal_ofNat]
  have f : ∑ i : L, b χ i ^ 2 * (t i)⁻¹ = ((3 * (b χ (A χ)).re : ℝ):ℂ) := by
    simp only [pow_two,first p hs hx χ,hx,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.conj_eq_iff_re.mp (real ix _)]
  have s : ∑ i : L, b χ i ^ 2 * (t i)^2 = ((3 * (b χ (A χ)).re : ℝ):ℂ) := by
    simpa only [← pow_two,hx,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.conj_eq_iff_re.mp (real ix _)] using second p hs rank ix hx χ
  have m := (TwistMoment.project (t) (b χ) (ribbonTwist_norm_one (r))
    (real ix) (A) (twist p hs) n f s).1
  linarith only [m]

/-- Projection of the sum of two different three-rows. Equality
determines the pairing against the positive row. -/
theorem double (rank : Fintype.card I = 5) (ix : isIntegralRow χ) (iy : isIntegralRow ψ)
    (hx : dualCodegree χ = 3) (hy : dualCodegree ψ = 3) (ne : χ ≠ ψ) :
    let β := fun i : L => b χ i + b ψ i
    let cost := 9 * ∑ ρ : R, (β (A ρ)).re ^ 2
    let limit := 54 + 18 * ((β (A χ)).re + (β (A ψ)).re)
    cost ≤ limit ∧
      (cost = limit → ∀ f : L → ℂ, ∑ i, TwistMoment.average (t) β i * f i =
        3 * ∑ ρ : R, β (A ρ) * f (A ρ)) := by
  intro β cost limit
  have re (i : L) : conj (β i) = β i := by simp only [β,map_add,real ix,real iy]
  have sq (i : L) : β i ^ 2 =
      b χ i * b χ i + b χ i * b ψ i + b ψ i * b χ i + b ψ i * b ψ i := by
    dsimp only [β]; ring
  have n : ∑ i : L, β i ^ 2 = ((18:ℝ):ℂ) := by
    simp only [sq,Finset.sum_add_distrib,orthogonal p hs ix hx,orthogonal p hs iy hy,
      ite_eq_right ne,ite_eq_right ne.symm,ite_true,Complex.ofReal_ofNat]
    norm_num
  let a := 3 * ((β (A χ)).re + (β (A ψ)).re)
  have e : (a:ℂ) = 3 * b χ (A χ) + 3 * b χ (A ψ) + 3 * b ψ (A χ) + 3 * b ψ (A ψ) := by
    simp only [a,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat,
      fun i => Complex.conj_eq_iff_re.mp (re i)]
    unfold β; ring

  have f : ∑ i : L, β i ^ 2 * (t i)⁻¹ = (a:ℂ) := by
    simp only [sq,add_mul,Finset.sum_add_distrib,first p hs hx,first p hs hy,hx,hy,e]
  have s : ∑ i : L, β i ^ 2 * (t i)^2 = (a:ℂ) := by
    simp only [sq,add_mul,Finset.sum_add_distrib,second p hs rank ix hx,
      second p hs rank iy hy,hx,hy,e]
  have m := TwistMoment.project (t) β (ribbonTwist_norm_one (r))
    re (A) (twist p hs) n f s
  have w : limit = 3*18 + 6*a := by unfold limit a; ring
  rw [w]
  exact m

end restrictedRow

namespace restrictedRow
local notation "b" => restrictedRow

include hp in
theorem pairing (ix : isIntegralRow χ) (iy : isIntegralRow ψ)
    (hx : dualCodegree χ = 3) (hy : dualCodegree ψ = 3) (a : χ ≠ d) (c : ψ ≠ d) :
    let β := fun i : L => b χ i + b ψ i
    ∑ i, TwistMoment.average (t) β i * b d i = 4 * (D:ℂ) := by
  intro β
  have re (i : L) : conj (β i) = β i := by simp only [β,map_add,real ix,real iy]
  have fd (i : L) : conj (b d i) = b d i := by
    rw [restrictedRow,RingHom.comp_apply,fusionFPCharacter_of]
    exact Complex.conj_ofReal _
  have orth : ∑ i, β i * b d i = 0 := by
    simp only [β,add_mul,Finset.sum_add_distrib,orthogonal p hs ix hx,
      orthogonal p hs iy hy,ite_eq_right a,ite_eq_right c,add_zero]
  have one : ∑ i, β i * b d i * (t i)⁻¹ = ((2*D:ℝ):ℂ) := by
    have q : b χ (A d) = 1 := line_three_perron p hs hp hx
    have w : b ψ (A d) = 1 := line_three_perron p hs hp hy
    simp only [β,add_mul,Finset.sum_add_distrib,first p hs hx,first p hs hy,
      fp_codegree,q,w,mul_one,Complex.ofReal_add,two_mul]
  rw [TwistMoment.pairing (t) β (ribbonTwist_norm_one (r)) re (b d) fd orth one]
  push_cast
  ring

end restrictedRow

end CatLib.RankFive.Quadratic
