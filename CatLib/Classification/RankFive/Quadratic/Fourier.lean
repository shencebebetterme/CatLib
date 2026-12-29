/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:38:14 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.SecondOrbit
public import CatLib.FusionCategory.Indicators.PerronQuadratic

/-! # The common conductor of the two quadratic orbits -/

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

/-- The joint estimate at discriminant five also follows if the
conductor is strictly larger, since it differs by a square factor. -/
private theorem joint_descend {n c : ℕ} (p : 0 < n)
    (mult : ∃ k : ℤ, (n:ℤ) = c * k^2) (disc : c = 5)
    {δ γ : ℝ} (gap : δ^2 ≤ 1/n)
    (odd : Odd n → |γ| ≤ 1/Real.sqrt n)
    (even : Even n → 2*|δ|+|γ| ≤ 2/Real.sqrt n)
    (five : n = 5 → |4*δ+γ| ≤ 3/Real.sqrt 5) :
    4*δ + γ ≤ 3 / Real.sqrt 5 := by
  subst c
  by_cases q : n = 5
  · exact (le_abs_self _).trans (five q)
  obtain ⟨k,hk⟩ := mult
  have large : (20:ℝ) ≤ n := by
    norm_num at hk
    have two : k ≤ -2 ∨ 2 ≤ k := by
      by_contra! h
      obtain ⟨b,l⟩ := h
      interval_cases k <;> norm_num at hk <;> omega
    have : 4 ≤ k^2 := by rcases two with a|a <;> nlinarith
    exact_mod_cast (show 20 ≤ n by omega)
  have dn : 0 < (n:ℝ) := by exact_mod_cast p
  have a : δ ≤ 1/Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt dn.le,one_pow]
    exact gap
  have b : γ ≤ 2/Real.sqrt n := by
    rcases Nat.even_or_odd n with e|e
    · linarith only [even e,abs_nonneg δ,le_abs_self γ]
    · exact (le_abs_self _).trans ((odd e).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have v : 6/Real.sqrt n ≤ 3/Real.sqrt 5 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,div_pow,Real.sq_sqrt dn.le,Real.sq_sqrt (by norm_num)]
    rw [div_le_div_iff₀ dn (by norm_num)]
    linarith only [large]
  simp only [div_eq_mul_inv] at a b v ⊢
  linarith only [a,b,v]

namespace Frame
variable (S : Frame C)

theorem lift_apply {z : ℂ} (h : z ∈ K) : dimensionFieldLift C S.involution z = S.τ z :=
  (dimensionFieldLift_apply C S.involution ⟨_,h⟩).trans (S.involution_apply _)

private theorem term {ρ : R} {u v : ℝ}
    (a : dualCodegree ρ = u) (b : S.τ (dualCodegree ρ) = v) :
    ‖dimensionFieldLift C S.involution ((dualCodegree ρ)⁻¹) - (dualCodegree ρ)⁻¹‖^2 =
      (1/v-1/u)^2 := by
  have h : dualCodegree ρ ∈ K := ordinaryCodegree_conjugate_mem_dimensionField ρ .refl
  rw [S.lift_apply ((K).inv_mem h),map_inv₀,b,a,← Complex.ofReal_inv,
    ← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,one_div,one_div]

variable [Fintype (GrothendieckRing C →+* ℂ)] {S}

theorem Second.projection (B : S.Second) {c : ℕ} (upper : (S.c:ℝ) ≤ c)
    (projection : ∑ ρ : R, ‖dimensionFieldLift C S.involution ((dualCodegree ρ)⁻¹) -
      (dualCodegree ρ)⁻¹‖^2 ≤ 2/(c:ℝ)) :
    S.P.gap^2 + B.H.gap^2 ≤ 1/(S.c:ℝ) := by
  have pos : 0 < (S.c:ℝ) := by exact_mod_cast (show 0 < S.c by have := S.five; omega)
  have h : dualCodegree d = (S.P.hi:ℂ) := by rw [fp_codegree,S.top]
  have k : S.τ (dualCodegree d) = (S.P.lo:ℂ) := by rw [fp_codegree,S.bot]
  have w : S.τ (dualCodegree S.other) = (S.P.hi:ℂ) := by
    rw [S.other_codegree,← S.bot,(trace_conjugate S.pair globalFPDim_mem_dimensionField).2,S.top]
  have g : S.τ (dualCodegree B.ξ) = (B.f:ℝ) := by rw [B.third,map_natCast]; push_cast; rfl
  rw [B.triple.full_sum,S.term h k,S.term S.other_codegree w,
    S.term B.hi (B.swap.trans B.lo),S.term B.lo (B.swap_back.trans B.hi),
    S.term (ρ:=B.ξ) (u:=(B.f:ℝ)) (by simpa using B.third) g,sub_self,
    sub_sq_comm (1/S.P.hi),sub_sq_comm (1/B.H.hi)] at projection
  change S.P.gap^2 + S.P.gap^2 + (B.H.gap^2+B.H.gap^2+0^2) ≤ _ at projection
  have q := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) pos upper
  simp only [div_eq_mul_inv] at projection q ⊢
  linarith only [projection,q]

open FusionCenter
variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep:ℂ))
local notation "x" => perronReciprocal C
local notation "y" => indicatorPerron p hs hp

/-- The input from the common quadratic Fourier estimate. Both traces
come from the given pivot, and every complementary orbit is tested
against the same conductor. -/
structure Bounds (S : Frame C) (y₁ y₂ : ℝ) : Prop where
  projection : S.P.gap^2 ≤ 1/(S.c:ℝ)
  second : ∀ B : S.Second, S.P.gap^2 + B.H.gap^2 ≤ 1/(S.c:ℝ)
  small : y₁^2 * fusionGlobalFPDim (C:=C) ℂ ≤ 5
  joint : S.c = 5 → 4*S.P.gap + (y₂-y₁) ≤ 3 / Real.sqrt 5
theorem bounds (S : Frame C) :
    S.Bounds (y:ℂ).re (S.involution y:ℂ).re := by
  have flip : dimensionFieldLift C S.involution (Real.sqrt S.m : ℂ) =
      -(Real.sqrt S.m:ℂ) := (S.lift_apply S.radical).trans S.anti
  obtain ⟨n,mult,⟨n5,gap,odd,even,five⟩,all⟩ :=
    perron_quadratic_codegrees p hs hp S.degree S.involution S.involution_ne
      S.sf S.radical flip
  have pos : 0 < n := by omega
  have cp : 0 < (S.c:ℝ) := by exact_mod_cast (show 0 < S.c by have := S.five; omega)
  have upper : (S.c:ℝ) ≤ n := by
    obtain ⟨k,hk⟩ := mult
    have u : k ≠ 0 := by rintro rfl; simp at hk; omega
    have v : 1 ≤ k^2 := by have := sq_pos_of_ne_zero u; omega
    suffices (S.c:ℤ) ≤ (n:ℤ) by exact_mod_cast this
    rw [hk]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) v
  have e : (S.involution x:ℂ).re - (x:ℂ).re = S.P.gap := by
    rw [S.involution_apply,perronReciprocal_re,perronReciprocal_val,map_inv₀,
      S.bot,← Complex.ofReal_inv,Complex.ofReal_re,← S.top]
    simp only [ConjugatePair.gap,one_div]
  rw [e] at gap even five
  refine ⟨gap.trans (div_le_div_of_nonneg_left zero_le_one cp upper),
    (fun B => B.projection upper (all (Function.Embedding.refl _))),?_,
    (fun disc => joint_descend pos mult disc gap odd even five)⟩
  have b := (Complex.abs_re_le_norm (y:ℂ)).trans (indicatorPerron_norm_le p hs hp)
  rw [S.rank,perronReciprocal_re] at b
  have dp : 0 < D := fusionGlobalFPDim_pos
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,Real.sq_sqrt (by positivity),← div_eq_mul_inv] at v
  simpa using (le_div_iff₀ dp).mp v

end Frame

end CatLib.RankFive.Quadratic
