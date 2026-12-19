/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:09:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralGenerators
public import CatLib.FusionCategory.Frobenius.SmallSpectrum

/-! # Every simple of golden FP dimension preserves integral ratios
without a pivotal structure, a self-duality hypothesis or a rank bound. -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ

open Perron
private theorem edge_one (occ : (B).Occurs a x y) : 1 ≤ N a x y := by
  have nz := Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ)
  unfold N
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz

private theorem golden_increase (eq : f a ^ 2 = f a + 1)
    (occ : (B).Occurs a x y) (lt : f x < f y) : f y = f a * f x := by
  have ax := pos a
  have px := pos x
  have py := pos y
  have one := edge_one occ
  have upper : N a x y * f y ≤ f a * f x := by
    rw [← Perron.row]
    exact single_le_sum (fun i _ => mul_nonneg (nonneg a x i) (pos i).le) (mem_univ y)
  have val : N a x y = 1 := by
    by_contra ne
    have lo : 2 ≤ N a x y := by
      unfold N at ne one ⊢
      exact_mod_cast (show 2 ≤ fusionMultiplicity ℂ a.rep x.rep y.rep from by
        have h₁ : 1 ≤ fusionMultiplicity ℂ a.rep x.rep y.rep := by exact_mod_cast one
        have h₂ : fusionMultiplicity ℂ a.rep x.rep y.rep ≠ 1 := by exact_mod_cast ne
        omega)
    have two : f a < 2 := by nlinarith
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right lo py.le).trans upper))
      (by nlinarith)
  rw [← Perron.row, sum_eq_single y]
  · rw [val,one_mul]
  · intro j _ ne
    by_cases z : N a x j = 0
    · rw [z,zero_mul]
    have h := edge_one ((Perron.occurs ..).mpr z)
    have col' : f x ≤ f a * f j := by
      rw [← Perron.col]
      exact (le_mul_of_one_le_left px.le h).trans
        (single_le_sum (fun i _ => mul_nonneg (nonneg a i j) (pos i).le) (mem_univ x))
    have add : f y + f j ≤ f a * f x := by
      rw [← Perron.row,← add_sum_erase _ _ (mem_univ y),val,one_mul]
      exact add_le_add_right ((le_mul_of_one_le_left (pos j).le h).trans
        (single_le_sum (fun i _ => mul_nonneg (nonneg a x i) (pos i).le)
          (mem_erase.mpr ⟨ne,mem_univ j⟩))) _
    exfalso
    have t := mul_le_mul_of_nonneg_left add ax.le
    rw [← mul_assoc,← sq,eq] at t
    nlinarith
  · simp

theorem small_actor_conjugate (lt : f a < 2) : ConjugateMass (d a ^ 2) (f a ^ 2) := by
  let s := simpleDoubleDualIso (C := C) ℂ
  have tp := squaredNormOfIso_totallyPositive ℂ s a
  rw [norm_eq C s,sq] at tp
  have rev (i : I) : ∑ j, (M a j i : ℂ) * d j = d a * d i := by
    have e (j : I) : M a j i = M (fusionDualClass ℂ a) i j := by
      unfold signedCoefficient
      rw [sign_reciprocity C a j i false,sign_reciprocity C a j i true]
    simp_rw [e]
    rw [(signed_weights C).row,simpleDimension_dual]
  have : Nonempty I := ⟨e₀⟩
  rw [sq (d a)]
  exact (SmallGraph.rectangular (fun i j : I => fusionMultiplicity ℂ a.rep i.rep j.rep)
    (M a) (by intro i j; have h := signMultiplicity_add C a i j; unfold signedCoefficient; omega)
    (by intro i j one; have h := signMultiplicity_add C a i j; unfold signedCoefficient; omega)
    f f pos pos (Perron.row a) (Perron.col a) (d) (d)
    (signed_weights C).nonzero (signed_weights C).nonzero (d a) (d a)
    ((signed_weights C).row a) rev tp.1 tp.2).2 lt

theorem golden_unit (eq : f a ^ 2 = f a + 1) : IsIntegral ℤ (d a)⁻¹ := by
  obtain ⟨τ,h⟩ := small_actor_conjugate (a := a) (by nlinarith)
  rw [Complex.ofReal_pow] at h
  have iv : IsIntegral ℤ (f a : ℂ) := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [← h]; exact ((dim_integral C a).pow 2).map τ.toRingEquiv.toRingHom.toIntAlgHom)
  have inv : (f a : ℂ)⁻¹ = f a - 1 := by
    apply inv_eq_of_mul_eq_one_right
    have e : (f a : ℂ)^2 = (f a : ℂ) + 1 := by exact_mod_cast eq
    linear_combination e
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [← τ.symm_apply_apply ((d a)⁻¹ ^ 2),inv_pow,map_inv₀,h,← inv_pow,inv]
  exact ((iv.sub isIntegral_one).pow 2).map τ.symm.toRingEquiv.toRingHom.toIntAlgHom

private theorem one_large (eq : f a ^ 2 = f a + 1)
    (occ : (B).Occurs a x y) (le : f x ≤ f y) :
    fusionMultiplicity ℂ a.rep x.rep y.rep = 1 ∧
      ∀ j, j ≠ y → (B).Occurs a x j → f j < f x := by
  have px := pos x
  have py := pos y
  have ax : f a < 2 := by nlinarith
  have one := edge_one occ
  have upper : N a x y * f y ≤ f a * f x := by
    rw [← Perron.row]
    exact single_le_sum (fun i _ => mul_nonneg (nonneg a x i) (pos i).le) (mem_univ y)
  constructor
  · have lt : N a x y < 2 := by
      by_contra! lo
      nlinarith
    unfold N at lt one
    have h₁ : 1 ≤ fusionMultiplicity ℂ a.rep x.rep y.rep := by exact_mod_cast one
    have h₂ : fusionMultiplicity ℂ a.rep x.rep y.rep < 2 := by exact_mod_cast lt
    omega
  intro j ne other
  have add : f y + f j ≤ f a * f x := by
    rw [← Perron.row,← add_sum_erase _ _ (mem_univ y)]
    exact add_le_add (le_mul_of_one_le_left py.le one)
      ((le_mul_of_one_le_left (pos j).le (edge_one other)).trans
        (single_le_sum (fun i _ => mul_nonneg (nonneg a x i) (pos i).le)
          (mem_erase.mpr ⟨ne,mem_univ j⟩)))
  nlinarith

private theorem sign_one (h : fusionMultiplicity ℂ a.rep x.rep y.rep = 1) :
    M a x y = 1 ∨ M a x y = -1 := by
  have e := signMultiplicity_add C a x y
  unfold signedCoefficient
  omega

private theorem golden_down (eq : f a ^ 2 = f a + 1)
    (occ : (B).Occurs a x y) (lt : f y < f x) : IsIntegral ℤ (d y / d x) := by
  let v := fusionDualClass ℂ a
  have e : f v ^ 2 = f v + 1 := by rw [f_dual,eq]
  have up : (B).Occurs v y x := ((B).occurs_left_dual ..).mp occ
  have same := golden_increase e up lt
  have one := (one_large e up lt.le).1
  have h : N v y x = 1 := by simp [N,one]
  have zero (j : I) (ne : j ≠ x) : ¬ (B).Occurs v y j := by
    intro other
    have rest : ∑ k ∈ univ.erase x, N v y k * f k = 0 := by
      have r := Perron.row v y
      rw [← add_sum_erase _ _ (mem_univ x),h,one_mul,← same] at r
      exact add_left_cancel (r.trans (add_zero _).symm)
    have bad := (le_mul_of_one_le_left (pos j).le (edge_one other)).trans
      (single_le_sum (fun i _ => mul_nonneg (nonneg v y i) (pos i).le)
        (mem_erase.mpr ⟨ne,mem_univ j⟩))
    exact (pos j).not_ge (bad.trans_eq rest)
  have col := (signed_weights C).row v y
  rw [sum_eq_single x] at col
  · have ht := golden_unit e
    rcases sign_one one with s|s
    · rw [s,Int.cast_one,one_mul] at col
      rw [col,div_mul_cancel_right₀ ((signed_weights C).nonzero y)]
      exact ht
    rw [s,Int.cast_neg,Int.cast_one,neg_one_mul] at col
    rw [show d x = -(d v * d y) from neg_eq_iff_eq_neg.mp col,div_neg,
      div_mul_cancel_right₀ ((signed_weights C).nonzero y)]
    exact ht.neg
  · intro j _ ne
    exact mul_eq_zero.mpr (Or.inl (by_contra fun nz => zero j ne ((signed_weights C).support _ _ _ nz)))
  · simp


private theorem golden_ratio_integral (eq : f a ^ 2 = f a + 1)
    (occ : (B).Occurs a x y) : IsIntegral ℤ (d y / d x) := by
  rcases lt_or_ge (f y) (f x) with lt|le
  · exact golden_down eq occ lt
  obtain ⟨one,less⟩ := one_large eq occ le
  let term (j : I) := (M a x j : ℂ) * (d j / d x)
  have sum : (∑ j, term j) = d a := by
    simp only [term,← mul_div_assoc,← Finset.sum_div, (signed_weights C).row,
      mul_div_cancel_right₀ _ ((signed_weights C).nonzero x)]
  have rest : IsIntegral ℤ (∑ j ∈ univ.erase y, term j) := by
    apply IsIntegral.sum
    intro j hj
    by_cases zero : (M a x j : ℂ) = 0
    · simpa only [term,zero,zero_mul] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
    have hit := (signed_weights C).support a x j zero
    exact (isIntegral_intCast _).mul (golden_down eq hit (less j (mem_erase.mp hj).1 hit))
  rw [sum_erase_eq_sub (mem_univ y),sum] at rest
  have part := (dim_integral C a).sub rest
  rw [sub_sub_cancel] at part
  rcases sign_one one with h|h
  · simpa [term,h] using part
  simpa [term,h] using part.neg

theorem golden_safe (eq : f a ^ 2 = f a + 1) (U : Set I) : Safe U a := by
  intro i _ j occ
  have dual : f (fusionDualClass ℂ a) ^ 2 = f (fusionDualClass ℂ a) + 1 := by rw [f_dual,eq]
  exact ⟨golden_ratio_integral eq occ,
    golden_ratio_integral dual (((B).occurs_left_dual a i j).mp occ)⟩

end CatLib.Frobenius.Tower.OrbitDegree