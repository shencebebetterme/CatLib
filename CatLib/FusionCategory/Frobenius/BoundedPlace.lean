/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:41:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightedWords
public import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.Finsupp.Encodable

/-! # A coefficient place integral on any prescribed finite set -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace BoundedPlace
open MvPolynomial Filter

variable {J : Type} {ℓ : ℕ} [Fact ℓ.Prime]

theorem scale (x : J → PadicAlgCl ℓ) :
    ∃ a : J → ℚ, (∀ i, a i ≠ 0) ∧ ∀ i, ‖(a i : PadicAlgCl ℓ) * x i‖ ≤ 1 := by
  have e (i : J) : ∃ n : ℕ, ‖(ℓ : PadicAlgCl ℓ) ^ n * x i‖ ≤ 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (padic_small ℓ)).mul_const
      ‖x i‖
    rw [zero_mul] at h
    obtain ⟨n,v⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
    exact ⟨n,by rw [norm_mul,norm_pow]; exact le_of_lt v⟩
  choose n h using e
  have pos := (Fact.out : ℓ.Prime).pos
  refine ⟨fun i => (ℓ : ℚ) ^ n i,fun _ => by positivity,fun i => ?_⟩
  simpa only [Rat.cast_pow,Rat.cast_natCast] using h i

def dilation (a : J → ℚ) : MvPolynomial J ℚ →ₐ[ℚ] MvPolynomial J ℚ :=
  aeval fun i => C (a i) * X i

theorem dilation_injective {a : J → ℚ} (h : ∀ i, a i ≠ 0) : Injective (dilation a) := by
  have e : (dilation (fun i => (a i)⁻¹)).comp (dilation a) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,dilation,aeval_X,map_mul,aeval_C,algebraMap_eq,← mul_assoc,AlgHom.id_apply]
    rw [← map_mul,mul_inv_cancel₀ (h i),map_one,one_mul]
  exact LeftInverse.injective (g := dilation (fun i => (a i)⁻¹))
    (fun p => DFunLike.congr_fun e p)

theorem embed [Countable J] (j : MvPolynomial J ℚ →+* ℂ) (h : Injective j)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ κ : ℂ ≃+* PadicAlgCl ℓ, ∀ i, ‖κ (j (X i))‖ ≤ 1 := by
  obtain ⟨e⟩ := padic_iso ℓ
  obtain ⟨a,y,z⟩ := scale fun i => e (j (X i))
  let b := e.toRingHom.comp (j.comp (dilation a).toRingHom)
  have i : Injective b := e.injective.comp (h.comp (dilation_injective y))
  let K := FractionRing (MvPolynomial J ℚ)
  let u (w : MvPolynomial J ℚ × MvPolynomial J ℚ) : K := algebraMap _ K w.1 / algebraMap _ K w.2
  have : Countable K := Surjective.countable (f := u) (fun z => by
    obtain ⟨v,w,_,h⟩ := IsFractionRing.div_surjective (MvPolynomial J ℚ) z
    exact ⟨(v,w),h⟩)
  obtain ⟨κ,r⟩ := padic_extend (IsFractionRing.lift (K := K) h) (IsFractionRing.lift (K := K) i)
  refine ⟨κ,fun t => ?_⟩
  have s := r (algebraMap (MvPolynomial J ℚ) K (X t))
  rw [IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap] at s
  rw [s]
  change ‖e (j (dilation a (X t)))‖ ≤ 1
  rw [dilation,aeval_X,map_mul,map_mul,← algebraMap_eq,RingHom.map_rat_algebraMap]
  change ‖e (a t : ℂ) * e (j (X t))‖ ≤ 1
  rw [map_ratCast]
  exact z t

theorem rational (r : ℚ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [Fact ℓ.Prime], ‖(r : PadicAlgCl ℓ)‖ ≤ 1 := by
  filter_upwards [eventually_gt_atTop r.den] with ℓ h t
  have d : ‖(r.den : PadicAlgCl ℓ)‖ = 1 := by
    simpa only [map_natCast] using (norm_algebraMap' (PadicAlgCl ℓ) (r.den : ℚ_[ℓ])).trans
      (Padic.norm_natCast_eq_one_iff.mpr
        (t.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt r.den_pos h)))
  rw [Rat.cast_def,norm_div,d,div_one]
  exact IsUltrametricDist.norm_intCast_le_one _ _

theorem polynomial (p : MvPolynomial J ℚ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [Fact ℓ.Prime], ∀ b : MvPolynomial J ℚ →+* PadicAlgCl ℓ,
      (∀ i, ‖b (X i)‖ ≤ 1) → ‖b p‖ ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    filter_upwards [rational r] with ℓ h _ b _
    rw [← algebraMap_eq,RingHom.map_rat_algebraMap]
    exact h
  | add _ _ h k =>
    filter_upwards [h,k] with ℓ i j _ b e
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (i b e) (j b e))
  | mul_X _ i h =>
    filter_upwards [h] with ℓ k _ b e
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (e i)).trans (k _ e)

end BoundedPlace


end CatLib.Frobenius.Growth
