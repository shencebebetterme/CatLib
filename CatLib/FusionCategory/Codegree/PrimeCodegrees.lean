/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:32:41 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.SafePrime
public import CatLib.FusionCategory.Pointed.Spherical
public import CatLib.NumberTheory.PrimeCyclotomicDescent

/-! # All irreducible formal codegrees in prime spherical dimension -/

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ)
local notation "f" => representationCodegree ρ
include P hs hp dim

/-- If p/f is integral and p is itself a codegree, a nontrivial integer
divisor of f must be p. Without such a divisor the entire codegree orbit
would consist of the rational integer p. -/
theorem Witness.div_prime {x : ℂ} (w : Witness C x) (h : IsIntegral ℤ ((p:ℂ)/x)) :
    IsIntegral ℤ (x / (p:ℂ)) := by
  by_cases small : SmallPowers x 1
  · have a := of_spherical P hs
    rw [dim] at a
    obtain ⟨σ,e⟩ := w.transitive small a
    have eq : x = (p:ℂ) := σ.injective (by rw [e,map_natCast])
    rw [eq,div_self (by exact_mod_cast hp.ne_zero)]
    exact isIntegral_one
  rw [← indivisible_iff w.dn w.ne] at small
  push Not at small
  obtain ⟨m,hm,b⟩ := small
  have d : m ∣ p := by
    apply dvd_of_integral_natCast_div (K := ℂ) (by omega)
    rw [← div_mul_div_cancel₀ w.ne]
    exact h.mul b
  rcases (Nat.dvd_prime hp).mp d with e|e
  · omega
  exact e ▸ b

include irr

theorem formal_units :
    IsIntegral ℤ ((f)/(p:ℂ)) ∧ IsIntegral ℤ ((p:ℂ)/(f)) := by
  have a := (representationCodegree_conditions ρ irr (fun i => P.iso.app i.rep)).2
  rw [intrinsic_eq_spherical _ P hs,dim] at a
  exact ⟨(of_representation ρ irr).div_prime P hs hp dim a,a⟩

/-- Count conjugates by distinguishing the pivotal characters on one
object realizing p/f. -/
theorem formal_degree_lt : degree (f) < p := by
  have int := (of_representation ρ irr).dn.choose
  let := adjoin.finiteDimensional (int.tower_top (A := ℚ))
  let K := ℚ⟮(f)⟯
  choose σ ext using extend_complex_embedding K
  have inj : Function.Injective (fun j => σ j (f)) := by
    intro i j e
    apply adjoin_algHom_ext ℚ
    rintro x (rfl : x = (f))
    exact (ext i (AdjoinSimple.gen ℚ (f))).symm.trans (e.trans (ext j (AdjoinSimple.gen ℚ (f))))
  by_cases per : F = (p:ℂ)
  · have pt := FusionGrading.pointed_of_prime_globalFPDim (C:=C) hp (by exact_mod_cast per)
    obtain ⟨Q,sq,one⟩ := pointed_spherical pt
    obtain ⟨X,e⟩ := spherical_representationCodegree_quotient_dimension Q sq ρ irr
    have d : (f) = (∑ i : L, pivotalDimension ℂ Q i.rep ^ 2) / pivotalDimension ℂ Q X := by
      rw [← e, div_div_eq_mul_div,mul_div_cancel_left₀ _ (sphericalGlobalDimension_ne_zero Q sq)]
    have fix (j) : σ j (f) = (f) := by
      rw [d,pivotalDimension_sum_simples ℂ Q X]
      simp only [one,map_div₀,map_sum,map_one,map_mul,map_natCast,map_pow]
    have sub : Subsingleton (K →ₐ[ℚ] ℂ) := ⟨fun i j => inj ((fix i).trans (fix j).symm)⟩
    rw [degree_finrank int,← AlgHom.card ℚ K ℂ]
    exact (Fintype.card_le_one_iff_subsingleton.mpr sub).trans_lt hp.one_lt
  obtain ⟨X,e⟩ := spherical_representationCodegree_quotient_dimension P hs ρ irr
  rw [dim] at e
  have d : (f) = (p:ℂ) / pivotalCharacter P (GrothendieckRing.of X) := by
    rw [pivotalCharacter_of,← e,div_div_eq_mul_div,mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)]
  have b := joint_degree_bound P hs hp.pos dim per σ (by
    intro i j eq
    apply inj
    have w : σ i (pivotalCharacter P (GrothendieckRing.of X)) =
        σ j (pivotalCharacter P (GrothendieckRing.of X)) :=
      DFunLike.congr_fun eq (GrothendieckRing.of X)
    change σ i (f) = σ j (f)
    rw [d,map_div₀,map_div₀,w,map_natCast,map_natCast])
  rw [AlgHom.card,← degree_finrank int] at b
  omega

theorem formal_prime_field :
    (f) ∈ indicatorValueField ℂ p ∧ conj (f) = (f) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨n,e⟩ := prime_exponent P hs hp dim
  let r := ribbonCenterOfSpherical ℂ P hs
  have dv : ribbonTwistLevel r ∣ p^(n+1) := e.dvd.trans (pow_dvd_pow _ (by omega))
  obtain ⟨X,a⟩ := spherical_representationCodegree_quotient_dimension P hs ρ irr
  rw [dim] at a
  have d : (f) = (p:ℂ) / pivotalDimension ℂ P X := by
    rw [← a,div_div_eq_mul_div,mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)]
  refine ⟨?_,by rw [d,map_div₀,map_natCast,sphericalDimension_real P hs X]⟩
  apply prime_cyclotomic_descent (n:=n) hp ℚ⟮(f)⟯ _ _ (mem_adjoin_simple_self ℚ (f))
  · apply adjoin_simple_le_iff.mpr
    rw [d]
    exact div_mem (IntermediateField.natCast_mem _ _) (pivotalDimension_mem_twistLevelField P hs r
      (centerBraidingTwist_induced P) ((ribbonTwistLevel_dvd_iff r _).mp dv) X)
  · rw [← degree_finrank (of_representation ρ irr).dn.choose]
    exact formal_degree_lt P hs hp dim ρ irr

theorem formal_degree_dvd (large : 2 < p) : degree (f) ∣ (p-1)/2 := by
  let K := ℚ⟮(f)⟯
  obtain ⟨mem,real⟩ := formal_prime_field P hs hp dim ρ irr
  have fixed : ∀ x ∈ K, conj x = x := by
    have eq : (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp K.val = K.val := by
      apply adjoin_algHom_ext ℚ
      rintro x (rfl : x = (f))
      exact real
    exact fun x hx => DFunLike.congr_fun eq (⟨x,hx⟩ : K)
  have d := twice_real_degree_dvd_totient K large (adjoin_simple_le_iff.mpr mem) fixed
  rw [Nat.totient_prime hp,← degree_finrank (of_representation ρ irr).dn.choose] at d
  obtain ⟨t,ht⟩ := d
  exact ⟨t,by rw [ht,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]⟩

end CatLib.Codegree
