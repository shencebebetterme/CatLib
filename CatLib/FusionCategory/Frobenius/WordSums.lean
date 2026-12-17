/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:12:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialTraceEstimate

/-! # Cyclic shifts on chosen realizations of finite sums

A chosen realization of a sum may carry a different presentation
from the object supplied by the global biproduct instance.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordNormBounds
open CategoryTheory MonoidalCategory Limits
open scoped NNReal

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [HasFiniteBiproducts C] {p : PivotalStructure C}
    {Word : C → Prop} (s : WordNormBounds p Word)

def HasWordSums : Prop :=
  ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) →
    ∃ P, Word P ∧ ∃ e : P ≅ ⨁ U, (∀ j, s.size (biproduct.ι U j ≫ e.inv) ≤ 1) ∧
      ∀ j, s.size (e.hom ≫ biproduct.π U j) ≤ 1

variable [MonoidalPreadditive C] {X W B : C}

/-- Assemble bounded transition maps into a single morphism on the sum.
The relation with `L` is checked on each summand. -/
private theorem assembleWord (hX : Word X)
    {m : ℕ} (U : Fin m → C) (hU : ∀ j, Word (U j)) (L : X ⊗ B ⟶ B)
    (P : C) (hp : Word P) (e : P ≅ ⨁ U) (hπ : ∀ j, s.size (e.hom ≫ biproduct.π U j) ≤ 1)
    (q : P ⟶ B) (r : ℝ≥0)
    (step : ∀ j, ∃ F : X ⊗ U j ⟶ P,
      F ≫ q = X ◁ ((biproduct.ι U j ≫ e.inv) ≫ q) ≫ L ∧ s.size F ≤ r) :
    ∃ M : X ⊗ P ⟶ P, M ≫ q = X ◁ q ≫ L ∧ s.size M ≤ r := by
  choose F hF hbound using step
  let row j := e.hom ≫ biproduct.π U j
  have total : ∑ j, (row j ≫ biproduct.ι U j) ≫ e.inv = 𝟙 P := by
    simp only [row, Category.assoc]
    simp_rw [← Category.assoc (biproduct.π U _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
      Iso.hom_inv_id]
  refine ⟨∑ j, X ◁ row j ≫ F j, ?_, ?_⟩
  · rw [Preadditive.sum_comp]
    simp_rw [Category.assoc, hF, ← Category.assoc, ← whiskerLeft_comp,
      ← Category.assoc (row _)]
    rw [← Preadditive.sum_comp, ← whiskerLeft_sum, ← Preadditive.sum_comp,
      total, Category.id_comp]
  · refine s.sum_le (s.tensor hX hp) hp _ _ _ fun j ↦ ?_
    refine (s.comp_le (s.tensor hX hp) (s.tensor hX (hU j)) hp _ _).trans
      ((mul_le_of_le_one_left (by simp) ?_).trans (hbound j))
    rw [← id_tensorHom, s.tensor_eq hX hX hp (hU j)]
    exact mul_le_one' (s.id_le hX) (hπ j)

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

/-- Construct the intertwining epimorphism and the norm-controlled shift.
Density of the scalar sizes to the `m`th power suffices for any strict
upper bound `R`, also when the return arrow is zero. -/
theorem shifts_of_word_sums (hs : s.HasWordSums) (v : AbsoluteValue k ℝ≥0)
    (dense : ∀ m : ℕ, 0 < m → ∀ {A R : ℝ≥0}, A < R → ∃ a : k, A < v a ^ m ∧ v a ^ m ≤ R)
    (scalar : ∀ {A D}, Word A → Word D → ∀ (a : k) (f : A ⟶ D), s.size (a • f) = v a * s.size f)
    (hX : Word X) (hW : Word W) (L : X ⊗ B ⟶ B)
    (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B) :
    s.HasControlledShifts L π i := by
  intro m hm R hR
  obtain ⟨a, ha, hv⟩ := dense m hm hR
  have hpos : 0 < v a := by
    apply pos_of_ne_zero
    intro h
    rw [h, zero_pow hm.ne'] at ha
    exact (not_lt_of_ge bot_le) ha
  have hn : a ≠ 0 := by
    intro h
    exact hpos.ne (by rw [h, map_zero])
  let U : Fin m → C := fun j ↦ actionWord X W j.val
  have hw (n : ℕ) : Word (actionWord X W n) := by
    induction n with
    | zero => exact hW
    | succ _ ih => exact s.tensor hX ih
  have hU (j) : Word (U j) := hw _
  obtain ⟨P,hp,e,hι,hπ⟩ := hs U hU
  let col j := biproduct.ι U j ≫ e.inv
  let q : P ⟶ B := e.hom ≫ biproduct.desc (fun j ↦ a⁻¹ ^ j.val • iteratedAction L π j.val)
  have hq (j) : col j ≫ q = a⁻¹ ^ j.val • iteratedAction L π j.val :=
    by simp only [col,q,Category.assoc,Iso.inv_hom_id_assoc,biproduct.ι_desc]
  let inc : W ⟶ P := col ⟨0, hm⟩
  have hq₀ : inc ≫ q = π := by
    refine (hq ⟨0, hm⟩).trans ?_
    change a⁻¹ ^ (0 : ℕ) • π = π
    rw [pow_zero, one_smul]
  have hepi : Epi q := epi_of_epi_fac
    (show (i ≫ inc) ≫ q = 𝟙 B by rw [Category.assoc, hq₀, hi])
  suffices ∃ M : X ⊗ P ⟶ P, M ≫ q = X ◁ q ≫ L ∧ s.size M ≤ v a by
    obtain ⟨M, hM, hsize⟩ := this
    exact ⟨_, hp, M, q, hepi, hM, (pow_le_pow_left₀ (by simp) hsize m).trans hv⟩
  apply s.assembleWord hX U hU L P hp e hπ q
  rintro ⟨j, hj⟩
  change ∃ F : X ⊗ U ⟨j,hj⟩ ⟶ P, F ≫ q = X ◁ (col ⟨j,hj⟩ ≫ q) ≫ L ∧ s.size F ≤ v a
  rw [hq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  change ∃ F : actionWord X W (j+1) ⟶ P,
    F ≫ q = a⁻¹ ^ j • iteratedAction L π (j+1) ∧ s.size F ≤ v a
  by_cases hnext : j + 1 < m
  · let b : Fin m := ⟨j+1, hnext⟩
    refine ⟨a • col b, ?_, ?_⟩
    · rw [Linear.smul_comp, hq, smul_smul]
      change (a * a⁻¹ ^ (j+1)) • iteratedAction L π (j+1) = _
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    · rw [scalar (hU b) hp]
      exact mul_le_of_le_one_right (by simp) (hι b)
  · have last : m = j + 1 := by omega
    let A := iteratedAction L π (j+1) ≫ i
    refine ⟨a⁻¹ ^ j • (A ≫ inc), ?_, ?_⟩
    · rw [Linear.smul_comp, Category.assoc, hq₀]
      simp only [A, Category.assoc, hi, Category.comp_id]
    · have hA : s.size A ≤ v a ^ j * v a := by
        rw [last] at ha
        rw [← pow_succ]
        exact ha.le
      rw [scalar (hw (j+1)) hp, map_pow, map_inv₀, inv_pow,
        inv_mul_le_iff₀ (pow_pos hpos j)]
      exact (s.comp_le (hw (j+1)) hW hp A _).trans
        ((mul_le_of_le_one_right (by simp) (hι ⟨0, hm⟩)).trans hA)

end CatLib.Frobenius.WordNormBounds
