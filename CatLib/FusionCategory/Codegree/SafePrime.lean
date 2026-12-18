/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:30:16 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.SphericalBound
public import CatLib.FusionCategory.Dimension.PrimeExponent
public import CatLib.FusionCategory.Codegree.Prime
public import CatLib.FusionCategory.Dimension.CategoricalImage

/-! # The safe prime theorem for spherical fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
open IntermediateField
variable (P : PivotalStructure C) (hs : P.IsSpherical)
    {p : ℕ} (hp : p.Prime) (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (p:ℂ))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

attribute [local instance] centerRigid

include P hs hp dim

theorem perron_degree_dvd (large : 2 < p) : degree F ∣ (p-1)/2 := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨n,e⟩ := prime_exponent P hs hp dim
  let r := ribbonCenterOfSpherical ℂ P hs
  have dv : ribbonTwistLevel r ∣ p^(n+1) :=
    e.dvd.trans (pow_dvd_pow _ (by omega))
  let K := ℚ⟮F⟯
  have mem : F ∈ indicatorValueField ℂ (p^(n+1)) :=
    globalFPDim_mem_sphericalDimensionField P hs (indicatorValueField ℂ (p^(n+1))).toSubfield
      fun i => pivotalDimension_mem_twistLevelField P hs r (centerBraidingTwist_induced P)
        ((ribbonTwistLevel_dvd_iff r _).mp dv) _
  have real : ∀ x ∈ K, conj x = x := by
    have eq : (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp K.val = K.val := by
      apply adjoin_algHom_ext ℚ
      rintro x (rfl : x = F)
      exact Complex.conj_ofReal _
    exact fun x hx => DFunLike.congr_fun eq (⟨x,hx⟩ : K)
  have lt : 2 < p^(n+1) := large.trans_le (Nat.le_self_pow (by omega) _)
  have d := twice_real_degree_dvd_totient K lt (adjoin_simple_le_iff.mpr mem) real
  rw [Nat.totient_prime_pow_succ hp,← degree_finrank (of_perron (C:=C)).dn.choose] at d
  have low : degree F < p := by
    by_cases h : F = (p:ℂ)
    · have a : minpoly ℤ (p:ℂ) = Polynomial.X - Polynomial.C (p:ℤ) := by
        simpa using (minpoly.eq_X_sub_C_of_algebraMap_inj (p:ℤ) (Int.cast_injective (α := ℂ)))
      rw [h,degree,a,Polynomial.natDegree_X_sub_C]
      omega
    have := perron_degree_bound P hs hp.pos dim h
    omega
  have pos : 0 < degree F := minpoly.natDegree_pos (of_perron (C:=C)).dn.choose
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos low)
  have c2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) large)
  have b := ((c2.mul_right cop).pow_left n).symm.dvd_of_dvd_mul_left d
  obtain ⟨t,ht⟩ := b
  exact ⟨t,by rw [ht,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]⟩

theorem perron_degree_one (one : degree F = 1) :
    IsPointedTensorCategory (C := C) := by
  obtain ⟨z,hz⟩ := integral_of_degree_one (of_perron (C:=C)).dn.choose one
  have e : fusionGlobalFPDim (C:=C) ℂ = (z:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast,hz]
  have pos : 0 < z := by exact_mod_cast (fusionGlobalFPDim_pos (C:=C)).trans_eq e
  have val : fusionGlobalFPDim (C:=C) ℂ = (z.toNat:ℝ) := by
    rw [e,← Int.cast_natCast,Int.toNat_of_nonneg pos.le]
  let s := fun i : L => P.iso.app i.rep
  have dv : z.toNat ∣ p := by
    apply dvd_of_integral_natCast_div (K := ℂ) (by omega)
    have a := dimension_div_perron s
    rw [intrinsic_eq_spherical s P hs,dim,val,Complex.ofReal_natCast] at a
    exact a
  rcases (Nat.dvd_prime hp).mp dv with h|h
  · rw [h,Nat.cast_one] at val
    have eq := categoricalDimOfIso_eq_one_of_globalFPDim_eq_one ℂ val s
    rw [intrinsic_eq_spherical s P hs,dim] at eq
    exact (hp.ne_one (by exact_mod_cast eq)).elim
  · exact FusionGrading.pointed_of_prime_globalFPDim hp (h ▸ val)

theorem safe_prime_dimension (safe : ((p-1)/2).Prime) (large : 5 < p) :
    IsPointedTensorCategory (C := C) := by
  rcases (Nat.dvd_prime safe).mp (perron_degree_dvd P hs hp dim (by omega)) with a|a
  · exact perron_degree_one P hs hp dim a
  by_cases ne : F = p
  · apply FusionGrading.pointed_of_prime_globalFPDim hp
    exact_mod_cast ne
  have := perron_degree_bound P hs hp.pos dim ne
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  omega

omit P hp dim hs in
theorem fibonacci_norm_dvd {x : ℂ} (int : IsIntegral ℤ x) (e : x^2-5*x+5 = 0) :
    absNorm x ∣ 5 := by
    have root : Polynomial.aeval x (Polynomial.X^2-5*Polynomial.X+5 : Polynomial ℤ) = 0 := by simpa [map_ofNat] using e
    have h := map_dvd Polynomial.constantCoeff (minpoly.isIntegrallyClosed_dvd int root)
    have a : (minpoly ℤ x).coeff 0 ∣ (5:ℤ) := by
      change Polynomial.constantCoeff (minpoly ℤ x) ∣ (5:ℤ)
      simpa [map_ofNat] using h
    simpa [absNorm] using Int.natAbs_dvd_natAbs.mpr a

omit dim in
/-- Theorem 5.5, with spherical structure but no braiding. -/
theorem safe_prime_norm (safe : ((p-1)/2).Prime)
    (norm : absNorm (∑ i : L, pivotalDimension ℂ P i.rep ^ 2) = p) :
    IsPointedTensorCategory (C := C) ∨ p = 5 := by
  let x := ∑ i : L, pivotalDimension ℂ P i.rep ^ 2
  have w : Witness C x := of_spherical P hs
  by_cases irr : ∃ z : ℤ, x = z
  · obtain ⟨z,e⟩ := irr
    have nonneg : 0 ≤ z := by
      have a : (∑ i : L, (pivotalDimension ℂ P i.rep).re ^ 2) = (z:ℝ) := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum,Complex.ofReal_intCast,← e]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Complex.ofReal_pow,Complex.conj_eq_iff_re.mp (sphericalDimension_real P hs i.rep)]
      have b : 0 ≤ (z:ℝ) := by rw [← a];exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact_mod_cast b
    have dim' : x = (z.toNat:ℂ) := by rw [e,← Int.cast_natCast,Int.toNat_of_nonneg nonneg]
    change absNorm x = p at norm
    rw [dim',absNorm_nat] at norm
    by_cases eq : p = 5
    · exact .inr eq
    rw [norm] at dim'
    exact .inl (safe_prime_dimension P hs hp dim' safe (by have := safe.two_le;omega))
  · have sq : Squarefree (absNorm x) := by rw [show absNorm x = p from norm];exact hp.prime.squarefree
    have dvd := fibonacci_norm_dvd w.dn.choose (w.fibonacci sq irr).1
    rw [show absNorm x = p from norm] at dvd
    exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp dvd)

end CatLib.Codegree
