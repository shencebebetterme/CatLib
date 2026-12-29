/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:27:21 +08:00
-/
module

import CatLib.FusionCategory.Finiteness.GrothendieckMaps
public import CatLib.Classification.RankFive.Quadratic.InertPrime
public import CatLib.Classification.RankFive.Quadratic.ColumnMoments
public import CatLib.Classification.RankFive.Quadratic.SecondTrace

/-! # The partner of an integral three-row at an inert prime -/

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
variable {M : Ideal (integralClosure ℤ ℂ)}
variable {χ ψ ξ : GrothendieckRing C →+* ℂ}

omit [Fintype (GrothendieckRing C →+* ℂ)] in
theorem three_integral (S : Frame C) (hχ : dualCodegree χ = 3) : isIntegralRow χ :=
  integral_row_of_small S.rank S.perfect S.degree.ge χ (n:=3) (by simpa using hχ) (by decide)

theorem Second.inert (B : S.Second) (h : B.f = 3) : 12 ≤ S.c := by
  by_contra! e
  have disc : S.c = 5 ∨ S.c = 8 := by have := discr_split S.discr; omega
  obtain ⟨M,m,u⟩ := prime_above Nat.prime_three
  norm_num at u
  have f := B.third
  rw [h] at f
  obtain ⟨ρ,hr,ne,r⟩ := S.rest_partner disc m u (B.triple.cycle.mem.mpr (Or.inl rfl))
    B.integral f (by decide) (by decide)
  rcases B.triple.mem.mp hr with rfl|rfl|rfl
  · exact S.inert_partner disc r u B.integral f (by decide) B.mem
      (fun i => by rw [← B.partner]; rfl)
      B.triple.outer.symm B.triple.right.symm B.triple.left
  · exact S.inert_partner disc r u B.integral f (by decide)
      (fun i => by rw [← B.partner]; exact (trace_conjugate S.pair (B.mem i)).1)
      (fun i => by rw [← B.partner]; exact (trace_conjugate S.pair (B.mem i)).2)
      B.triple.right.symm B.triple.outer.symm B.triple.left.symm
  · exact ne rfl

/-- Congruent integral rows have a difference divisible by three,
which is still perpendicular to the Perron row after division. -/
theorem partner_norm (a : χ ∈ S.rest) (b : ψ ∈ S.rest) (ne : χ ≠ ψ)
    (hx : dualCodegree χ = 3) (iy : isIntegralRow ψ)
    {g : ℕ} (hy : dualCodegree ψ = g)
    (under : M.under ℤ = Ideal.span {(3:ℤ)})
    (red : SameReduction M χ ψ) : 15 ≤ g ∧ 9 ∣ 3+g := by
  have ix := S.three_integral hx
  have rx := row_real ix
  have ry := row_real iy
  choose x ex using ix
  choose y ey using iy
  have dif (i : I) : ∃ z : ℤ, χ (of i.rep) - ψ (of i.rep) = 3 * z := by
    obtain ⟨z,hz⟩ := red.dvd_sub (p:=3) under i.rep (ex i) (ey i)
    exact ⟨z,by rw [ex,ey]; exact_mod_cast hz⟩
  choose v hv using dif
  have unit : v o = 0 := by
    have h := hv o
    rw [row_unit,row_unit,sub_self] at h
    exact_mod_cast (show (v o:ℂ) = 0 by linear_combination - h/3)
  have vr : ∑ i : I, (v i:ℂ) * d (of i.rep) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0)
    simp only [Finset.mul_sum,←mul_assoc,← hv,sub_mul,Finset.sum_sub_distrib,
      perron_orthogonal a,perron_orthogonal b,sub_zero,mul_zero]

  have len : 9 * ∑ i : I, v i ^2 = 3 + (g:ℤ) := by
    have xx := cross_character χ χ
    have xy := cross_character χ ψ
    have yy := cross_character ψ ψ
    simp only [rx,ry,ite_true,ite_eq_right ne,hx,hy] at xx xy yy
    have t : ∑ i : I, (χ (of i.rep)-ψ (of i.rep)) ^ 2 = 3 + (g:ℂ) := by
      simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,
        ←Finset.mul_sum,xy,mul_zero,sub_zero]
      simp only [pow_two,xx,yy]
    simp only [hv,mul_pow,←Finset.mul_sum] at t
    norm_num at t
    exact_mod_cast t
  have k := S.long_relation v (by rw [unit]; decide) (by omega) vr
  refine ⟨?_,?_⟩
  · rw [Fintype.sum_eq_add_sum_subtype_ne _ (o),unit,zero_pow (by decide : 2 ≠ 0),zero_add] at len
    change 9 * (∑ i : Nonunit C, v i.val ^2) = 3 + (g:ℤ) at len
    omega
  · exact_mod_cast (show (9:ℤ) ∣ 3+(g:ℤ) from ⟨_,len.symm⟩)

end Frame

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}
variable {M : Ideal (integralClosure ℤ ℂ)}
variable {χ ψ ξ : GrothendieckRing C →+* ℂ}

theorem Triple.partner_bound (T : S.Triple χ ψ ξ)
    (proj : S.P.gap^2 ≤ 1/S.c) (disc : S.c = 5 ∨ S.c = 8)
    (m : M.IsPrime) (under : M.under ℤ = Ideal.span {(3:ℤ)})
    (red : SameReduction M χ ψ)
    (hx : dualCodegree χ = 3) (iy : isIntegralRow ψ) (iz : isIntegralRow ξ)
    {g k : ℕ} (hy : dualCodegree ψ = g) (hz : dualCodegree ξ = k) :
    9 ∣ 3 + g ∧ ¬ 3 ∣ k := by
  have x := T.mem.mpr (Or.inl rfl)
  have y := T.mem.mpr (Or.inr (Or.inl rfl))
  have z := T.mem.mpr (Or.inr (Or.inr rfl))
  obtain ⟨lower,div⟩ := partner_norm x y T.left hx iy hy under red
  refine ⟨div,?_⟩
  intro small
  have high : 9 ≤ k := by
    by_contra! short
    have pos := dualCodegree_positive ξ
    rw [hz,Complex.natCast_re] at pos
    have pos : 0 < k := by exact_mod_cast pos
    obtain ⟨ρ,r,ne,red'⟩ := S.rest_partner disc m under z iz hz small (by omega)
    have t : SameReduction M χ ξ := by
      rcases T.mem.mp r with rfl|rfl|rfl
      · exact red'.symm
      · exact red.trans red'.symm
      · exact (ne rfl).elim
    have := (partner_norm x z T.outer hx iz hz under t).1
    omega
  have bound := rational_mass_sq S.P (show 0 < g by omega)
    (S.rational_norm_dvd ψ hy) proj
  have mass := T.rational_mass (f:=3) (by simpa using hx) hy hz
  norm_num at mass
  rw [← one_div,← one_div] at mass
  have e : 1/(g:ℝ) ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast lower)
  have q : 1/(k:ℝ) ≤ 1/9 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast high)
  have z1 : 1/(S.c:ℝ) ≤ 1/5 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast S.five)
  have z2 : 4/(g:ℝ)^2 ≤ 4/15^2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast lower) _)
  have le : 2/3 - 1/15 - 1/9 ≤ S.P.mass := by linarith only [mass,e,q]
  linarith only [bound,z1,z2,pow_le_pow_left₀ (by norm_num) le 2]

theorem Triple.pair_or_integral (T : S.Triple χ ψ ξ) (h : dualCodegree χ = 3) :
    (∃ σ : G, σ.toRingHom.comp ψ = ξ) ∨ isIntegralRow ψ ∧ isIntegralRow ξ := by
  by_cases pair : ∃ σ : G, σ.toRingHom.comp ψ = ξ
  · exact Or.inl pair
  have fixed (σ : G) : σ.toRingHom.comp ψ = ψ := by
    rcases T.mem.mp (S.rest_stable (T.mem.mpr (Or.inr (Or.inl rfl))) σ) with e|e|e
    · apply False.elim
      apply T.left
      refine GrothendieckRing.ext_of_simple ℂ (fun i => ?_)
      obtain ⟨x,hx⟩ := S.three_integral h i
      have u : σ (ψ (of i.rep)) = χ (of i.rep) := DFunLike.congr_fun e _
      exact σ.injective (by rw [hx,map_intCast,u,hx])
    · exact e
    · exact (pair ⟨σ,e⟩).elim
  right
  have iy := isIntegralRow_of_fixed ψ fixed
  refine ⟨iy,fun i => ?_⟩
  obtain ⟨a,ha⟩ := S.three_integral h i
  obtain ⟨b,hb⟩ := iy i
  obtain ⟨c,hc⟩ := S.rest_integer (fun ρ => ρ (of i.rep))
    (fun _ => grothendieck_character_isIntegral _ _) (fun _ _ => rfl)
  rw [T.sum,ha,hb] at hc
  exact ⟨c-(a+b),by push_cast; rw [hc,add_sub_cancel_left]⟩

end Frame

end CatLib.RankFive.Quadratic
