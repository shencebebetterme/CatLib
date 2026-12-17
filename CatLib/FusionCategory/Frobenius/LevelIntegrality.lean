/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:53:28 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RankArithmetic
public import CatLib.FusionCategory.Witt.IntegralPrimePower
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.NumberTheory.CodegreeNorm

/-! # Frobenius–Perron dimensions at small modular twist levels -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter IntermediateField
open scoped Classical ComplexConjugate
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem rational_real {n : ℕ} (lo : 2 < n) (two : n.totient = 2)
    {x : ℝ} (mem : (x : ℂ) ∈ indicatorValueField ℂ n) :
    ∃ q : ℚ, x = q := by
  let H := ℚ⟮(x : ℂ)⟯
  have real : H ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange :=
    adjoin_simple_le_iff.mpr ⟨x,rfl⟩
  have dv := twice_real_degree_dvd_totient H lo (adjoin_simple_le_iff.mpr mem) (fun z hz => by
    obtain ⟨a,rfl⟩ := real hz
    exact Complex.conj_ofReal a)
  rw [two] at dv
  have bot : H = ⊥ := finrank_eq_one_iff.mp
    (Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by simpa using dv)))
  have hx : (x : ℂ) ∈ H := mem_adjoin_simple_self _ _
  rw [bot] at hx
  obtain ⟨q,hq⟩ := mem_bot.mp hx
  exact ⟨q,Complex.ofReal_injective (by rw [Complex.ofReal_ratCast]; exact hq.symm)⟩

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "N" => ribbonTwistLevel r

include hm in
/-- The Perron row is a Hopf-link character, so it lies in the field of
the actual twist level for any modular ribbon structure. -/
theorem fpDim_mem_levelField (X : C) : (fusionFPDim ℂ X : ℂ) ∈ indicatorValueField ℂ N := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let hs := r.isSpherical
  let u := ribbonCenterOfSpherical ℂ p hs
  have hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  have eq : ribbonTwistLevel u = N :=
    braidedPairTwistLevel r p (fun _ => rfl) (hopfLinkCharacter_injective_of_isModular r hm) u hu hs
  let K := indicatorValueField ℂ N
  have dim (j : SimpleClass C) : ribbonTrace ℂ r j.rep (𝟙 _) ∈ K := by
    rw [ribbonTrace_id_eq_pivotalDimension]
    exact pivotalDimension_mem_twistLevelField p hs u hu
      ((ribbonTwistLevel_dvd_iff u N).mp (dvd_of_eq eq)) j.rep
  have twist (j : SimpleClass C) : twistScalar ℂ r j ∈ K :=
    subset_adjoin ℚ _ ((ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _) j)
  have nz (j : SimpleClass C) : twistScalar ℂ r j ≠ 0 :=
    (twistScalar_isOfFinOrder ℂ r j (Vafa.simpleTwist_isOfFinOrder ℂ r j)).isUnit.ne_zero
  obtain ⟨i,h⟩ := characters_exhaustive (simpleBasis (C := C) ℂ) (hopfLinkCharacter r)
    (hopfLinkCharacter_injective_of_isModular r hm) rfl
    (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
  rw [fusionFPDim_sum_simples,Complex.ofReal_sum]
  apply K.sum_mem
  intro j _
  rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  apply K.mul_mem (K.natCast_mem _)
  rw [← fusionFPCharacter_of]
  change (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)) (GrothendieckRing.of j.rep) ∈ K
  rw [← h,hopfLinkCharacter_simple]
  apply K.div_mem _ (dim i)
  have link := twist_mul_sMatrix r i j
  have tr := ribbonTrace_twist_pow ℂ r (i.rep ⊗ j.rep) 1
  simp only [pow_one] at tr
  rw [tr] at link
  rw [show r.sMatrix ℂ i j = _ from (eq_div_iff (mul_ne_zero (nz i) (nz j))).mpr
    (by simpa [mul_comm] using link)]
  apply K.div_mem _ (K.mul_mem (twist i) (twist j))
  exact K.sum_mem fun a _ => K.mul_mem (K.mul_mem (twist a) (K.natCast_mem _)) (dim a)

include hm in
/-- In particular, levels 3, 4 and 6 force integrality. -/
theorem integral_of_quadratic_level (lo : 2 < N) (two : (ribbonTwistLevel r).totient = 2) :
    IsIntegralFusion (C := C) ℂ := by
  intro X
  obtain ⟨q,hq⟩ := rational_real lo two (fpDim_mem_levelField r hm X)
  exact integral_fpDim_of_rat ℂ q hq

include hm in
/-- For weakly integral modular categories the global FP dimension divides
a power of the ribbon twist level. -/
theorem global_dvd_level_pow (w : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ d m : ℕ, fusionGlobalFPDim (C := C) ℂ = d ∧ d ∣ N ^ m := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let hs := r.isSpherical
  let u := ribbonCenterOfSpherical ℂ p hs
  have hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  have eq : frobeniusSchurExponent p hs = N :=
    braidedPairTwistLevel r p (fun _ => rfl) (hopfLinkCharacter_injective_of_isModular r hm) u hu hs
  have mass : (fusionGlobalFPDim (C := C) ℂ : ℂ) = (sphericalDimensionInteger p : ℂ) := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C)),Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((fusionFPDim ℂ i.rep ^ 2 : ℝ) : ℂ) = _
    rw [← norm_pivotalDimension_eq_of_weaklyIntegral p hs w]
    exact ribbonDimension_norm_sq r i
  obtain ⟨z,hz⟩ := w
  have pos : 0 < z := by
    suffices h : 0 < (z : ℝ) by exact_mod_cast h
    rw [← hz,fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))]
    exact Finset.sum_pos (fun i _ => pow_pos (fusionFPDim_simple_character.1 i) _)
      ⟨fusionUnitClass ℂ,Finset.mem_univ _⟩
  let d := z.toNat
  have hd : fusionGlobalFPDim (C := C) ℂ = d := by
    rw [hz,show d = z.toNat from rfl,← Int.cast_natCast,Int.toNat_of_nonneg pos.le]
  rw [hd,Complex.ofReal_natCast] at mass
  obtain ⟨m,a,ha⟩ := dvd_pow_of_prime_support (x := sphericalDimensionInteger p)
    (y := (N : integralClosure ℤ ℂ)) (fun P _ h => by
      rw [← eq]; exact (categoricalCauchy p hs P).mp h)
  refine ⟨d,m,hd,?_⟩
  have dne : (d : ℤ) ≠ 0 := by
    dsimp [d]; omega
  have div : (d : ℤ) ∣ ((N ^ m : ℕ) : ℤ) := by
    apply dvd_of_integral_div dne
    have e := congrArg (fun x : integralClosure ℤ ℂ => (x : ℂ)) ha
    have cast : ((N : integralClosure ℤ ℂ) : ℂ) = (N : ℂ) :=
      map_natCast (integralClosure ℤ ℂ).val _
    simp only [Subalgebra.coe_pow,cast,Subalgebra.coe_mul,← mass] at e
    push_cast
    rw [e,mul_div_cancel_left₀ _ (by exact_mod_cast dne : (d : ℂ) ≠ 0)]
    exact a.property
  exact_mod_cast div

include hm in
/-- A prime-power level in the integral case gives a pointed Morita partner. -/
theorem group_theoretical_of_prime_power_level (integral : IsIntegralFusion (C := C) ℂ)
    {q a : ℕ} (hq : q.Prime) (period : N ∣ q ^ a) : IsGroupTheoreticalFusion ℂ C := by
  obtain ⟨d,m,hd,dvd⟩ := global_dvd_level_pow r hm integral.isWeaklyIntegral
  have h : d ∣ q ^ (a * m) := by rw [pow_mul]; exact dvd.trans (pow_dvd_pow_of_dvd period m)
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp h
  exact groupTheoretical_of_integral_primePower hq integral hd

end CatLib.Frobenius
