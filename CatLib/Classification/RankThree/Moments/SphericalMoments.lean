/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Indicators.SecondIndicator
public import CatLib.Classification.RankThree.Codegrees.CodegreeConjugacy

/-! # The two-moment obstruction for spherical rank-three categories

Transport the dimension and twist equations through a complex field
automorphism that sends the base dimensions to Frobenius–Perron dimensions.
The new central dimensions are positive sums of restriction multiplicities.
The second indicators remain fixed because they are integers.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib CatLib.RankTwo
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Section 5's numerical obstruction holds for the positive character
whenever the spherical dimension character is its Galois conjugate. -/
theorem twoMomentBound_of_conjugate (p : PivotalStructure C) (hs : p.IsSpherical)
    (P : Parameters) (l : Fin 3 ≃ SimpleClass C) (hl : l 0 = fusionUnitClass ℂ)
    (tab : categoryTable ℂ l = selfDualTable P.k P.l P.m P.n)
    (τ : ℂ ≃+* ℂ) (ch : ∀ i, τ (pivotalDimension ℂ p (l i).rep) = (P.dimension i : ℂ)) :
    P.TwoMomentBound (P.dimension 1) (P.dimension 2) := by
  classical
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let r := FusionCenter.ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  let Ds := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let D := ∑ i : Fin 3, P.dimension i ^ 2
  let z (b : SimpleClass (Center C)) := ribbonTrace ℂ r b.rep (𝟙 b.rep)
  let v (b : SimpleClass (Center C)) := ∑ j : Fin 3, (Module.finrank ℂ ((l j).rep ⟶ b.rep.1) : ℝ) * P.dimension j
  let θ (b : SimpleClass (Center C)) := twistScalar ℂ r b
  let w (b : SimpleClass (Center C)) := (v b / D)^2
  let c (b : SimpleClass (Center C)) := (τ (θ b)).re
  have dc : τ Ds = (D : ℂ) := by
    dsimp only [Ds, D]
    rw [← Equiv.sum_comp l, map_sum, Complex.ofReal_sum]
    simp only [map_pow, ch, Complex.ofReal_pow]
  have dpos : 0 < D := Finset.sum_pos (fun i _ => sq_pos_of_pos (P.dimension_character.positive i)) Finset.univ_nonempty
  have hn : Ds ≠ 0 := by
    intro h
    rw [h, map_zero] at dc
    exact dpos.ne' (by exact_mod_cast dc.symm)
  have zc (b) : τ (z b) = (v b : ℂ) := by
    dsimp only [z, v]
    rw [centerDimension_eq_pivotalDimension p r ht, pivotalDimension_sum_simples, ← Equiv.sum_comp l,
      map_sum, Complex.ofReal_sum]
    simp only [map_mul, map_natCast, ch, Complex.ofReal_mul, Complex.ofReal_natCast]
  have u : P.dimension 0 = 1 := by
    have eq := ch 0
    rw [hl, show pivotalDimension ℂ p (fusionUnitClass (C := C) ℂ).rep = 1 from
      (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p), map_one] at eq
    exact_mod_cast eq.symm
  have total : D = 1 + P.dimension 1 ^ 2 + P.dimension 2 ^ 2 := by simp [D, Fin.sum_univ_three, u]
  have norm (b) : Complex.normSq (τ (θ b)) = 1 := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    have power : τ (θ b) ^ n = 1 := by simpa only [map_pow, map_one] using congrArg τ hpow
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one power hn.ne', one_pow]
  have mom (n : ℕ) : moment w c n = (τ (∑ b, z b ^ 2 * θ b ^ n)).re / D ^ 2 := by
    have elem (b) : (τ (z b ^ 2 * θ b ^ n)).re = v b ^ 2 * cosinePower n (c b) := by
      rw [map_mul, map_pow, zc, ← Complex.ofReal_pow, map_pow, Complex.re_ofReal_mul, cosinePower_re _ (norm b)]
    rw [map_sum, Complex.re_sum]
    simp_rw [elem]
    change (∑ b, (v b / D)^2 * cosinePower n (c b)) = _
    simp_rw [div_pow, div_mul_eq_mul_div]
    rw [Finset.sum_div]
  have raw₀ : ∑ b, z b ^ 2 * θ b ^ 0 = Ds ^ 2 := by
    simp only [pow_zero, mul_one]
    exact center_ribbon_globalDimension_square p r ht
      (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
  have raw₁ : ∑ b, z b ^ 2 * θ b ^ 1 = Ds := by simpa only [pow_one] using center_gaussSum p hs r ht
  let ν (j : Fin 3) := secondIndicator p (l j).rep
  have raw₂ : ∑ b, z b ^ 2 * θ b ^ 2 = Ds * ∑ j : Fin 3, pivotalDimension ℂ p (l j).rep * ν j := by
    rw [center_gaussSum_pow p r ht, ← Equiv.sum_comp l, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have tr := induction_twistSquare_trace p hs r ht (l i).rep
    change _ * inductionTwistTrace r (l i) 2 = _
    rw [show inductionTwistTrace r (l i) 2 = Ds * ν i from tr]
    ring
  have sign (i) : τ (ν i) = ν i ∧ (ν i).re ≤ 1 := by
    rcases secondIndicator_simple p (l i).rep with e | e | e <;> simp [ν, e]
  let s := inducedUnitSupport (C := C)
  have mass : (∑ b ∈ s, w b) = 1 - 2*(P.b : ℝ)/P.c := by
    apply Complex.ofReal_injective
    have eq := congrArg τ (inducedUnit_codegree_mass p hs P l hl tab Ds rfl hn)
    rw [map_sum] at eq
    have coeff (b : SimpleClass (Center C)) :
        τ ((pivotalDimension ℂ p b.rep.1 / Ds)^2) = (w b : ℂ) := by
      rw [← centerDimension_eq_pivotalDimension p r ht]
      change τ ((z b / Ds)^2) = _
      simp only [map_pow, map_div₀, zc, dc, w, Complex.ofReal_pow, Complex.ofReal_div]
    simp_rw [coeff] at eq
    push_cast at eq ⊢
    simpa only [map_sub, map_one, map_div₀, map_mul, map_ofNat, map_intCast] using eq
  apply twoMomentBound_of_moments P _ _ w c (fun _ => sq_nonneg _) s
  · intro b hb
    have fixed : θ b = 1 := inducedUnitSupport_twist p r ht b hb
    simp [c, fixed]
  · exact mass.ge
  · rw [mom, raw₀, map_pow, dc, ← Complex.ofReal_pow, Complex.ofReal_re, div_self (pow_ne_zero _ dpos.ne')]
  · rw [mom, raw₁, dc, Complex.ofReal_re, ← total]
    field_simp
  · rw [mom, raw₂, map_mul, dc, Complex.re_ofReal_mul, map_sum, Complex.re_sum, ← total]
    have entry (i : Fin 3) : (τ (pivotalDimension ℂ p (l i).rep * ν i)).re ≤ P.dimension i := by
      rw [map_mul, ch, (sign i).1, Complex.re_ofReal_mul]
      simpa using mul_le_mul_of_nonneg_left (sign i).2 (P.dimension_character.positive i).le
    have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => entry i
    have bound := mul_le_mul_of_nonneg_left sum dpos.le
    rw [show (∑ i, P.dimension i) = 1 + P.dimension 1 + P.dimension 2 by rw [Fin.sum_univ_three, u]] at bound
    calc
      _ ≤ (D * (1 + P.dimension 1 + P.dimension 2)) / D^2 :=
        div_le_div_of_nonneg_right bound (sq_nonneg _)
      _ = _ := by field_simp

end CatLib.RankThree
