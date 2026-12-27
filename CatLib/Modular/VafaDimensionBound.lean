/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:19:19 +08:00
-/
module

public import CatLib.Modular.VafaPeriod
public import CatLib.Modular.GaussSumTorsion
public import CatLib.Modular.VafaCharacterBound
public import CatLib.Modular.IntegerGaussSumOver
import CatLib.Modular.SplitCriterion
import CatLib.Modular.Vafa.Theorems

/-! # Dimension bounds for ribbon twists (EGNO 8.18.2)

The weighted Vafa calculation gives an individual bound in every premodular
category. R567 gives the bound D^(5/2) for each twist through the center.
Bézout combines these bounds without any assumption on the codegrees. -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CatLib.Vafa
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "θ" => twistUnit k r
local notation "D" => ∑ i : I, d i ^ 2

/-- Anderson–Moore–Vafa bounds for a ribbon structure. Any square root
of the global dimension can be used. Only the central charge requires
nondegeneracy. -/
theorem andersonMooreVafa {z : k} (hz : z ^ 2 = D) :
    (D ≠ 0 ∧ IsAlgebraic ℚ D) ∧
      (∀ i : I, IsOfFinOrder (twistScalar k r i) ∧
        IsIntegral ℤ (z ^ 5 / (orderOf (twistScalar k r i) : k))) ∧
      (r.IsModular k →
        IsOfFinOrder (positiveGaussSum k r / z) ∧
          IsIntegral ℤ (4 * (Fintype.card I : k) * z ^ 5 /
            (orderOf (positiveGaussSum k r / z) : k))) := by
  let := BraidedFusionCategory.ofExisting k C
  let := AdmitsFusion.ofExisting k C
  have dim := r.intrinsicDim_eq_sum k
  have h := CatLib.TensorCategory.anderson_moore_vafa_proved r.θ (r.premodular k) z (hz.trans dim.symm)
  have e : CatLib.TensorCategory.globalDim k C ^ 2 * z = z ^ 5 := by rw [dim, ← hz]; ring
  refine ⟨dim ▸ h.1, ?_, ?_⟩
  · intro i
    have t := h.2.1 i
    rwa [e] at t
  · intro hm
    have g := (h.2.2 hm).2
    rw [gaussSum_eq_positive, e, mul_right_comm (4 : k)] at g
    exact g

omit [CharZero k] [Fintype I] in
private theorem simpleDim_integral (i : I) : IsIntegral ℤ (d i) :=
  pivotalDimension_isIntegral k r.toBraidingTwist.toPivotal i.rep

omit [CharZero k] in
private theorem weightedTwist (R : Subalgebra ℤ k) (δ : I → R) (hd : ∀ i, ((δ i : R) : k) = d i)
    (i : I) : (((∑ j : I, δ j ^ 2)^2 * δ i) ⊗ₜ[ℤ] Additive.ofMul (θ i)) = 0 := by
  let e := (Fintype.equivFin I).symm
  let n := categoryTable k e
  have comm (a b c) : n a b c = n b a c := (Linear.homCongr k (Iso.refl (e c).rep)
    (β_ (e a).rep (e b).rep)).finrank_eq
  have left (i j) : (∑ s, δ (e s) * (n i j s : R)) = δ (e i) * δ (e j) := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast]
    change (∑ s, ((δ (e s) : R) : k) * (n i j s : k)) = ((δ (e i) : R) : k) * ((δ (e j) : R) : k)
    simp_rw [hd, ribbonSimpleDimensionOver]
    rw [← pivotalDimension_tensor, pivotalDimension_sum_simples, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro s _
    exact mul_comm _ _
  have right (j s) : (∑ i, δ (e i) * (n i j s : R)) = δ (e j) * δ (e s) := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast]
    change (∑ i, ((δ (e i) : R) : k) * (n i j s : k)) = ((δ (e j) : R) : k) * ((δ (e s) : R) : k)
    simp_rw [hd]
    have h := dual_fusion_dimension_sum_over k r (e j) (e s)
    simp only [ribbonTrace_id_eq_ribbonSimpleDimensionOver] at h
    rw [← h, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro a _
    rw [comm a j]; exact mul_comm _ _
  have z := weighted_twist_tmul n (fun a => δ (e a)) (fun a => θ (e a)) comm left right
    (category_equations k r e) (e.symm i)
  rwa [show (∑ j, δ (e j)^2) = ∑ j, δ j^2 from Equiv.sum_comp e (fun j => δ j ^ 2), Equiv.apply_symm_apply] at z

/-- Bounds on any chosen family of simple twists. If each corresponding
dimension divides `a` among algebraic integers, their common order divides
`D²a` among algebraic integers. -/
theorem twistPeriod_divides_dimension_multiple {J : Type*} [Fintype J] [Nonempty J]
    (label : J → I) (a : k) (cof : J → k) (hi : ∀ j, IsIntegral ℤ (cof j))
    (ha : ∀ j, a = d (label j) * cof j) :
    IsIntegral ℤ ((D)^2 * a / (Finset.univ.lcm fun j => orderOf (θ (label j)) : ℕ)) := by
  let s := Set.range d ∪ Set.range cof
  let R := Algebra.adjoin ℤ s
  have fin : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  let : Module.Finite ℤ R := Algebra.finite_adjoin_of_finite_of_isIntegral fin (by
    rintro x (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact simpleDim_integral k r i
    · exact hi j)
  let δ (i : I) : R := ⟨d i, Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)⟩
  let c (j : J) : R := ⟨cof j, Algebra.subset_adjoin (Or.inr ⟨j,rfl⟩)⟩
  let j₀ : J := Classical.arbitrary J
  let b := δ (label j₀) * c j₀
  let z := (∑ i, δ i^2)^2 * b
  have ann (j : J) : z ⊗ₜ[ℤ] Additive.ofMul (θ (label j)) = 0 := by
    have ev : δ (label j) * c j = b := Subtype.ext ((ha j).symm.trans (ha j₀))
    have e := congrArg (c j • ·) (weightedTwist k r R δ (fun _ => rfl) (label j))
    rw [TensorProduct.smul_tmul', smul_eq_mul, smul_zero] at e
    have eb : c j * ((∑ i, δ i^2)^2 * δ (label j)) = z := by dsimp [z]; rw [← ev]; ring
    rwa [eb] at e
  let N := Finset.univ.lcm fun j => orderOf (θ (label j))
  have nz : N ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j _ => (twistUnit_isOfFinOrder k r _).orderOf_pos.ne'
  obtain ⟨q, eq⟩ := commonPeriod_dvd z (fun j => θ (label j)) ann
  have lift : (D)^2 * a = (N : k) * (q : k) := by
    have e := congrArg R.val eq
    simpa only [z, b, map_mul, map_sum, map_pow, map_natCast, Subalgebra.val_apply, δ, c, ← ha j₀, N] using e
  rw [lift, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr nz)]
  exact (Algebra.IsIntegral.isIntegral (R := ℤ) q).map R.val

/-- The weighted bound for every simple twist without nondegeneracy. -/
theorem twistOrder_divides_dimension_sq_mul_simple (i : I) :
    IsIntegral ℤ ((D)^2 * d i / (orderOf (θ i) : ℕ)) := by
  simpa using twistPeriod_divides_dimension_multiple k r (J := Unit) (fun _ => i) (d i)
    (fun _ => 1) (fun _ => isIntegral_one) (fun _ => (mul_one _).symm)

/-- The common period of the twists divides `D^(5/2)` once every squared
simple dimension divides `D`. In particular this applies to every modular
category, for either square root. -/
theorem twistPeriod_divides_five_halves {z : k} (hz : z^2 = D)
    (codes : ∀ i : I, IsIntegral ℤ ((D) / d i^2)) :
    IsIntegral ℤ (z^5 / (Finset.univ.lcm fun i : I => orderOf (θ i) : ℕ)) := by
  let : Nonempty I := ⟨fusionUnitClass (C := C) k⟩
  have integral (i : I) : IsIntegral ℤ (z / d i) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [div_pow,hz]; exact codes i)
  have e := twistPeriod_divides_dimension_multiple k r id z (fun i => z/d i) integral
    (fun i => (mul_div_cancel₀ _ (ribbonSimpleDimensionOver_ne_zero k r i)).symm)
  simpa only [id_eq,← hz, ← pow_mul, show 2*2 = 4 from rfl, ← pow_succ] using e

/-- The dimension and individual twist assertions of Anderson–Moore–Vafa. -/
theorem andersonMooreVafa_twists {z : k} (hz : z ^ 2 = D) :
    (D ≠ 0 ∧ IsAlgebraic ℚ D) ∧
      ∀ i : I, IsOfFinOrder (twistScalar k r i) ∧
        IsIntegral ℤ (z ^ 5 / (orderOf (twistScalar k r i) : k)) := by
  have h := andersonMooreVafa k r hz
  exact ⟨h.1,h.2.1⟩

/-- The least common period of the simple twists divides the fifth power
of either square root of the dimension in every premodular category. -/
theorem premodular_twistPeriod_divides_five_halves {z : k} (hz : z^2 = D) :
    IsIntegral ℤ (z^5 / (Finset.univ.lcm fun i : I => orderOf (θ i) : ℕ)) := by
  let : Nonempty I := ⟨fusionUnitClass (C := C) k⟩
  have h := (andersonMooreVafa_twists k r hz).2
  apply integral_div_period _ _ (fun i => (twistUnit_isOfFinOrder k r i).orderOf_pos.ne')
  intro i
  rw [← orderOf_units]
  exact (h i).2

/-- The modular twist-period bound from Etingof's proof. -/
theorem modular_twistPeriod_divides_five_halves (hm : r.IsModular k) {z : k} (hz : z^2 = D) :
    IsIntegral ℤ (z^5 / (Finset.univ.lcm fun i : I => orderOf (θ i) : ℕ)) :=
  twistPeriod_divides_five_halves k r hz (ribbonCodegree_isIntegral_over k r hm)

end CatLib.FusionCenter
