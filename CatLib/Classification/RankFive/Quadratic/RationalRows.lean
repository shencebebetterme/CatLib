/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:15:12 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.OrbitRows
public import CatLib.Classification.RankFive.Quadratic.NormDivisibility
public import CatLib.Classification.RankFive.Quadratic.FourFive

/-! # The reduction for three rational complementary codegrees -/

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


namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}
variable {χ ψ ξ : GrothendieckRing C →+* ℂ}

/-- After the inert-prime and repeated three-row tests, only the
four-five-five pattern remains for the indicator estimate. -/
theorem Triple.survivor (T : S.Triple χ ψ ξ)
    (proj : S.P.gap^2 ≤ 1/S.c) {f g h : ℕ}
    (hχ : dualCodegree χ = f) (hψ : dualCodegree ψ = g) (hξ : dualCodegree ξ = h)
    (hf : 3 ≤ f) (fg : f ≤ g) (gh : g ≤ h) (no3 : f = 3 → 4 ≤ g ∧ 12 ≤ S.c) :
    dualCodegree χ = 4 ∧ dualCodegree ψ = 5 ∧ dualCodegree ξ = 5 ∧
      S.c = 5 ∧ S.P.mass = 7/20 ∧ 400 ∣ S.P.norm := by
  have no4 : g = 4 → f ≠ 4 ∧ h ≠ 4 := by
    intro bg
    have er (ρ : R) (w : dualCodegree ρ = 4) : isIntegralRow ρ :=
      integral_row_of_small S.rank S.perfect S.degree.ge ρ (n:=4) (by simpa using w) le_rfl
    have w : dualCodegree ψ = 4 := by rw [hψ,bg]; norm_num
    constructor
    · intro bf
      have u : dualCodegree χ = 4 := by rw [hχ,bf]; norm_num
      exact no_two_four S.rank S.perfect χ ψ T.left (er _ u) (er _ w) u w
    · intro bh
      have u : dualCodegree ξ = 4 := by rw [hξ,bh]; norm_num
      exact no_two_four S.rank S.perfect ψ ξ T.right (er _ w) (er _ u) w u
  have n := square_lcm_dvd S.P.norm_pos (S.rational_norm_dvd χ hχ)
    (square_lcm_dvd S.P.norm_pos (S.rational_norm_dvd ψ hψ) (S.rational_norm_dvd ξ hξ))
  have mass := T.rational_mass hχ hψ hξ
  have a := rational_cases S.P S.trace_lower proj S.discr hf fg gh no3 no4 n mass
  rcases a with ⟨x,y,r⟩ | ⟨x,rfl,r⟩ | ⟨rfl,y,r⟩ | ⟨rfl,rfl,r⟩ |
    ⟨rfl,rfl,rfl,c⟩ | ⟨rfl,rfl,rfl,c⟩ | ⟨rfl,rfl,rfl,c⟩
  · exact (T.no_distinct hχ hψ hξ x y r).elim
  · exact (T.no_pair hχ hψ hξ x.ne r).elim
  · exact (T.cycle.no_pair hξ hχ hψ y.ne' r).elim
  · exact (T.no_triple hχ hψ hξ r).elim
  · norm_num at mass hχ hψ hξ
    exact ⟨hχ,hψ,hξ,c,mass,n⟩
  · norm_num at mass
    exact (no_four_eight S.P c proj S.trace_div n mass).elim
  · norm_num at mass
    exact (no_five_eight S.P c proj S.trace_div n mass).elim

theorem rational_survivor (S : Frame C) (proj : S.P.gap^2 ≤ 1/S.c)
    (rat : ∀ χ ∈ S.rest, S.τ (dualCodegree χ) = dualCodegree χ)
    (uniq : ∀ χ ∈ S.rest, ∀ ψ ∈ S.rest, χ ≠ ψ →
      dualCodegree χ = 3 → dualCodegree ψ = 3 → False)
    (inert : ∀ χ ∈ S.rest, dualCodegree χ = 3 → 12 ≤ S.c) :
    ∃ χ ψ ξ : R, S.Triple χ ψ ξ ∧ dualCodegree χ = 4 ∧ dualCodegree ψ = 5 ∧
      dualCodegree ξ = 5 ∧ S.c = 5 ∧ S.P.mass = 7/20 ∧ 400 ∣ S.P.norm := by
  obtain ⟨χ,ψ,ξ,T,ab,bc⟩ := S.sorted
  have a := T.mem.mpr (Or.inl rfl)
  have b := T.mem.mpr (Or.inr (Or.inl rfl))
  have e := T.mem.mpr (Or.inr (Or.inr rfl))
  obtain ⟨f,hχ,hf⟩ := S.natural (rat χ a)
  obtain ⟨g,hψ,hg⟩ := S.natural (rat ψ b)
  obtain ⟨h,hξ,_⟩ := S.natural (rat ξ e)
  rw [hχ,hψ,Complex.natCast_re,Complex.natCast_re] at ab
  rw [hψ,hξ,Complex.natCast_re,Complex.natCast_re] at bc
  refine ⟨χ,ψ,ξ,T,T.survivor proj hχ hψ hξ hf (by exact_mod_cast ab) (by exact_mod_cast bc) ?_⟩
  intro hf'
  have t : dualCodegree χ = 3 := by rw [hχ,hf']; norm_num
  refine ⟨?_,inert χ a t⟩
  by_contra! q
  exact uniq χ a ψ b T.left t (by rw [hψ,show g = 3 by omega]; norm_num)
end Frame

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}
variable {χ ψ ξ : GrothendieckRing C →+* ℂ}

/-- Integral rows in the complement are perpendicular to the vector
of irrational coefficients of the Perron dimensions. -/
theorem coeff_orthogonal (h : χ ∈ S.rest) (z : I → ℤ) (hz : ∀ i : I, χ (of i.rep) = z i) :
    ∑ i : Nonunit C, z i.val * S.coeff i.val = 0 := by
  obtain ⟨a,b⟩ := S.mem_rest.mp h
  have x := cross_character χ d
  have y := cross_character χ S.other
  simp only [ite_eq_right a,perron_entry,Complex.conj_ofReal] at x
  simp only [ite_eq_right b,S.other_entry,Complex.conj_ofReal] at y
  have eq : ∑ i : I, χ (of i.rep) * ((fusionFPDim ℂ i.rep:ℂ)-(S.value i:ℂ)) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,x,y,sub_self]
  have diff (i : I) : (fusionFPDim ℂ i.rep:ℂ)-(S.value i:ℂ) =
      (S.coeff i:ℂ) * (Real.sqrt S.c:ℂ) := by exact_mod_cast S.coeff_eq i
  simp only [diff,hz,← mul_assoc,← Finset.sum_mul] at eq
  have ne := S.radical_ne
  have u := (mul_eq_zero.mp eq).resolve_right ne
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (o),S.coeff_unit,Int.cast_zero,mul_zero,zero_add] at u
  exact_mod_cast u

theorem Triple.no_four_five (T : S.Triple χ ψ ξ)
    (hχ : dualCodegree χ = 4) (hψ : dualCodegree ψ = 5) (disc : S.c = 5)
    (mass : S.P.mass = 7/20) (div : 400 ∣ S.P.norm)
    {y : ℝ} (bound : y^2 * D ≤ 5)
    (joint : 4*S.P.gap + 1/10 - 2*y ≤ 3/Real.sqrt 5) : False := by
  have r := integral_row_of_small S.rank S.perfect S.degree.ge χ (n:=4)
    (by simpa using hχ) le_rfl
  choose z hz using r
  refine Quadratic.no_four_five S.P disc S.ord mass div (by rwa [S.top]) joint
    S.nonunit_card (fun i => S.coeff i.val) (fun i => z i.val) ?_ ?_
    (coeff_orthogonal (T.mem.mpr (Or.inl rfl)) z hz) (S.coeff_span hχ hψ)
  · rw [S.trace_eq]
    exact congrArg (· * _) (by exact_mod_cast disc : (S.c:ℤ) = 5)
  · simpa using integer_norm (f:=4) (by simpa using hχ) z hz

end Frame

end CatLib.RankFive.Quadratic
