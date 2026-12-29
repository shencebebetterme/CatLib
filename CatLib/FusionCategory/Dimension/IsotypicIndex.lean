/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:34:15 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Grading.TensorSupport
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionRing.Grading.PrimePower

/-! # A prime-index divisibility criterion for simple dimensions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] [IsAlgClosed k]
  {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]

private theorem prime_ratio_integral {p m : ℕ} (prime : p.Prime) (hm : 0 < m)
    {x y : ℝ} (hx : 0 < x) (ix : IsIntegral ℤ x) (eq : (p : ℝ) * y = m * x)
    (le : m * y ≤ x) (int : IsIntegral ℤ y) : IsIntegral ℤ (x / p) := by
  have b : (m : ℝ) ^ 2 ≤ p := by
    apply le_of_mul_le_mul_right _ hx
    calc
      _ = m * (m * x) := by ring
      _ = p * (m * y) := by rw [← eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)
  have small : m < p := by
    have a : m ^ 2 ≤ p := by exact_mod_cast b
    by_contra! ge
    exact (lt_mul_of_one_lt_right prime.pos prime.one_lt).not_ge
      ((Nat.mul_le_mul ge ge).trans (by simpa [pow_two] using a))
  have cop := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm small)
  have bez := Nat.gcd_eq_gcd_ab p m
  rw [cop.gcd_eq_one] at bez
  have b' : (1 : ℝ) = p * (p.gcdA m : ℝ) + m * (p.gcdB m : ℝ) := by exact_mod_cast bez
  have v : x / (p : ℝ) = x * p.gcdA m + y * p.gcdB m := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr prime.ne_zero)).mpr
    linear_combination x * b' - (p.gcdB m : ℝ) * eq
  rw [v]
  exact (ix.mul (isIntegral_intCast _)).add (int.mul (isIntegral_intCast _))

/-- If the right adjoint scales FP dimensions by a prime and the return of
a simple is isotypic, its FP dimension divided by that prime is an algebraic
integer. No weak integrality hypothesis is needed. -/
theorem prime_ratio_of_isotypic (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
    {U : D ⥤ C} [U.Additive] [U.PreservesMonomorphisms] (adj : F ⊣ U)
    {p : ℕ} (prime : p.Prime) (scale : ∀ Y, fusionFPDim k (U.obj Y) = p * fusionFPDim k Y)
    (i : SimpleClass C) (iso : simpleSupport {i} (U.obj (F.obj i.rep))) :
    IsIntegral ℤ (fusionFPDim k i.rep / (p : ℝ)) := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  have fp := fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm i.rep
  have pos := fusionFPDim_rep_pos k i
  have sum := (fusionFPDim_sum_simples k (F.obj i.rep)).symm.trans fp
  obtain ⟨j,_,h⟩ := (Finset.sum_pos_iff_of_nonneg
    (f := fun a : SimpleClass D => (Module.finrank k (a.rep ⟶ F.obj i.rep) : ℝ) * fusionFPDim k a.rep)
    (fun a _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos k a).le)).mp
      (lt_of_lt_of_eq pos sum.symm)
  let m := Module.finrank k (j.rep ⟶ F.obj i.rep)
  have jp := fusionFPDim_rep_pos k j
  have mp : 0 < m := by
    exact_mod_cast pos_of_mul_pos_left h jp.le
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp mp
  let := mono_of_nonzero_from_simple hf
  have val : (p : ℝ) * fusionFPDim k j.rep = m * fusionFPDim k i.rep := by
    rw [← scale,fusionFPDim_sum_simples k (U.obj j.rep),Finset.sum_eq_single i]
    · unfold m
      rw [simple_hom_finrank_swap k j.rep, (FusionCenter.adjointHomLinearEquiv k adj i.rep j.rep).finrank_eq]
    · intro l _ ne
      have z : Module.finrank k (l.rep ⟶ U.obj j.rep) = 0 := by
        by_contra a
        obtain ⟨g,hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero a)
        exact ne (iso l ⟨g ≫ U.map f,fun e => hg ((cancel_mono (U.map f)).mp (e.trans zero_comp.symm))⟩)
      rw [z,Nat.cast_zero,zero_mul]
    · simp
  have le : m * fusionFPDim k j.rep ≤ fusionFPDim k i.rep := by
    rw [← sum]
    exact Finset.single_le_sum (f := fun a : SimpleClass D =>
      (Module.finrank k (a.rep ⟶ F.obj i.rep) : ℝ) * fusionFPDim k a.rep)
      (fun a _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos k a).le) (Finset.mem_univ j)
  exact prime_ratio_integral prime mp pos (fusionFPDim_isIntegral k i.rep)
    val le (fusionFPDim_isIntegral k j.rep)

/-- Suppose the right adjoint scales FP dimensions by p. If the return
of a simple X is isotypic of type X, then p² divides FPdim(X)². -/
theorem prime_square_dvd_of_isotypic (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
    {U : D ⥤ C} [U.Additive] [U.PreservesMonomorphisms] (adj : F ⊣ U)
    {p : ℕ} (prime : p.Prime) (scale : ∀ Y, fusionFPDim k (U.obj Y) = p * fusionFPDim k Y)
    (i : SimpleClass C) (iso : simpleSupport {i} (U.obj (F.obj i.rep)))
    (weak : IsWeaklyIntegralFusion (C := C) k) :
    ∃ n : ℕ, fusionFPDim k i.rep ^ 2 = ((p ^ 2 * n : ℕ) : ℝ) := by
  have int := prime_ratio_of_isotypic k F adj prime scale i iso
  obtain ⟨n,_,e⟩ := weak.simple_fpDim_sqrt k i.rep
  have s : fusionFPDim k i.rep ^ 2 = n := by rw [e,Real.sq_sqrt (by positivity)]
  have dvd : p ^ 2 ∣ n := by
    apply dvd_of_integral_natCast_div (K := ℝ) (pow_ne_zero _ prime.ne_zero)
    rw [Nat.cast_pow,← s,← div_pow]
    exact int.pow 2
  obtain ⟨r,hr⟩ := dvd
  exact ⟨r,by rw [s,hr]⟩

end CatLib
