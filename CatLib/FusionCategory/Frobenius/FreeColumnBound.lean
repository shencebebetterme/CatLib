/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:17:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PermutationSpan
public import CatLib.FusionCategory.Frobenius.FiniteAlgebraCrossing
public import CatLib.FusionCategory.Finiteness.Functors
public import CatLib.GroupTheory.AdjacentPermutation
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Free columns and the Frobenius–Perron bound

To prove Lemma 2.1 one may work separately at each tensor length.
The linear readout of permutation matrix coefficients is enough. In
particular, both the source and coefficient object of a split family
can change with the length. This applies to finite pieces of graded
objects without bounding the dimensions of those pieces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidCoinvariants ArtinBraid Limits Module AdjacentRelations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The endomorphism algebra has dimension bounded by the square of
the FP dimension of the object. -/
theorem end_finrank_le (U : C) : (finrank ℂ (U ⟶ U) : ℝ) ≤ fusionFPDim ℂ U ^ 2 := by
  let := SimpleClass.fintype ℂ C
  have h : finrank ℂ (U ⟶ U) =
      ∑ i : SimpleClass C, finrank ℂ (i.rep ⟶ U) * finrank ℂ (i.rep ⟶ U) :=
    finrank_hom_from_image ℂ (𝟭 C) U U
  have hd : 0 ≤ fusionFPDim ℂ U := by
    rw [fusionFPDim_sum_simples]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ i).le
  rw [h, Nat.cast_sum, sq]
  conv_rhs => lhs; rw [fusionFPDim_sum_simples]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.cast_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_comm]
  exact (multiplicity_le_fpDim ℂ U i).trans (le_mul_of_one_le_right hd
    (one_le_fusionFPDim_of_nonzero ℂ i.rep (Simple.not_isZero _)))

/-- Left-parenthesized tensor powers have the expected FP dimension. -/
theorem fpDim_word (U : C) (n : ℕ) :
    fusionFPDim ℂ (word U n) = fusionFPDim ℂ U ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact fusionFPDim_unit ℂ
  | succ n ih =>
    change fusionFPDim ℂ (word U n ⊗ U) = _
    rw [fusionFPDim_tensor, ih, pow_succ]

variable {ι : Type*} {U : C} {n : ℕ}

/-- The matrix entries of a word permutation can be read linearly from
endomorphisms of one tensor power. -/
def HasPermutationColumns (U : C) (ι : Type*) (n : ℕ) : Prop :=
  ∃ L : (Fin n → ι) → (Fin n → ι) → ((word U n ⟶ word U n) →ₗ[ℂ] ℂ),
    (∀ x y, L x y (𝟙 _) = if x = y then 1 else 0) ∧
    ∀ i, i+1 < n → ∃ f : word U n ⟶ word U n, ∀ x y t,
      L x y (f ≫ t) = L (x ∘ transposition n i) y t

/-- The estimate of Lemma 2.1 at a fixed tensor length. -/
theorem HasPermutationColumns.estimate [Fintype ι] (h : HasPermutationColumns U ι n) :
    (Fintype.card ι : ℝ) ^ (2*n) ≤
      fusionFPDim ℂ U ^ (2*n) * (n + 1 : ℝ) ^ (Fintype.card ι ^ 2) := by
  obtain ⟨L, hid, hswap⟩ := h
  have perm (g : Equiv.Perm (Fin n)) :
      ∃ f, ∀ x y, L x y f = if x ∘ g = y then 1 else 0 := by
    have hg : g ∈ generated n (transposition n) := by rw [generated_transposition]; trivial
    induction hg using Submonoid.closure_induction_left with
    | one => exact ⟨𝟙 _, hid⟩
    | mul_left a ha b _ ih =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨f, hf⟩ := hswap i hi
      obtain ⟨g, hg⟩ := ih
      refine ⟨f ≫ g, fun x y => ?_⟩
      rw [hf, hg]
      rfl
  refine (PermutationSpan.dimension_bound L perm).trans ?_
  have hr := end_finrank_le (word U n)
  rw [fpDim_word, ← pow_mul, Nat.mul_comm] at hr
  exact mul_le_mul_of_nonneg_right hr (by positivity)

/-- Taking exponential growth rates removes the polynomial in the length. -/
theorem card_le_fpDim_of_permutationColumns [Fintype ι]
    (h : ∀ n, HasPermutationColumns U ι n) : (Fintype.card ι : ℝ) ≤ fusionFPDim ℂ U := by
  apply PermutationSpan.growth_bound _ (Fintype.card ι ^ 2) fun n => (h n).estimate
  let := SimpleClass.fintype ℂ C
  rw [fusionFPDim_sum_simples]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ i).le

/-- Split columns suffice, with arbitrary source and coefficient objects.
These objects can change with `n`, as for a finite truncation in a graded algebra. -/
theorem HasPermutationColumns.of_split {W A : C} (hW : ¬ IsZero W)
    (c : (Fin n → ι) → (W ⟶ word U n ⊗ A)) (p : (Fin n → ι) → (word U n ⊗ A ⟶ W))
    (hp : ∀ x, c x ≫ p x = 𝟙 W) (hp' : ∀ x y, x ≠ y → c x ≫ p y = 0)
    (hs : ∀ i, i+1 < n → ∃ f : word U n ⟶ word U n, ∀ x,
      c x ≫ f ▷ A = c (x ∘ transposition n i)) :
    HasPermutationColumns U ι n := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show 𝟙 W ≠ 0 from fun h => hW ((IsZero.iff_id_eq_zero W).mpr h))
  let L (x y : Fin n → ι) : (word U n ⟶ word U n) →ₗ[ℂ] ℂ :=
    { toFun t := φ (c x ≫ t ▷ A ≫ p y)
      map_add' f g := by simp [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
        Preadditive.comp_add]
      map_smul' r f := by simp [MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul] }
  refine ⟨L, ?_, ?_⟩
  · intro x y
    change φ (c x ≫ (𝟙 _) ▷ A ≫ p y) = _
    rw [id_whiskerRight, Category.id_comp]
    by_cases he : x = y
    · subst y
      rw [hp, hφ, ite_eq_left rfl]
    · rw [hp' x y he, map_zero, ite_eq_right he]
  · intro i hi
    obtain ⟨f, hf⟩ := hs i hi
    refine ⟨f, fun x y t => ?_⟩
    change φ (c x ≫ (f ≫ t) ▷ A ≫ p y) = φ (c _ ≫ t ▷ A ≫ p y)
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc (c x), hf]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A monomorphism on the word family provides the required matrix coefficients. -/
theorem HasPermutationColumns.of_mono [Fintype ι] {W A : C} (hW : ¬ IsZero W)
    (c : (Fin n → ι) → (W ⟶ word U n ⊗ A))
    (hm : Mono (biproduct.desc (f := fun _ : Fin n → ι => W) c))
    (hs : ∀ i, i+1 < n → ∃ f : word U n ⟶ word U n, ∀ x,
      c x ≫ f ▷ A = c (x ∘ transposition n i)) :
    HasPermutationColumns U ι n := by
  let F := fun _ : Fin n → ι => W
  let := FusionCategory.projective ℂ (⨁ F)
  let := injective_of_projective (⨁ F)
  let r := Injective.factorThru (𝟙 (⨁ F)) (biproduct.desc (f := F) c)
  have hp (x y : Fin n → ι) : c x ≫ r ≫ biproduct.π F y = biproduct.ι F x ≫ biproduct.π F y := by
    rw [← biproduct.ι_desc (f := F) c x, Category.assoc, ← Category.assoc (biproduct.desc _),
      show biproduct.desc (f := F) c ≫ r = 𝟙 _ from Injective.comp_factorThru .., Category.id_comp]
  exact HasPermutationColumns.of_split hW c (fun y => r ≫ biproduct.π F y)
    (fun x => (hp x x).trans (biproduct.ι_π_self _ _))
    (fun x y h => (hp x y).trans (biproduct.ι_π_ne _ h)) hs

namespace FreeColumn
variable [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    {u : ι → (𝟙_ C ⟶ U ⊗ A)}

/-- The family of products of any fixed length realizes all permutations
by negative crossings. -/
theorem SplitFamily.permutationColumns (hu : SplitFamily u) (hA : ¬ IsZero A) (n : ℕ) :
    HasPermutationColumns U ι n := by
  obtain ⟨p, hp, hp'⟩ := hu.products n
  apply HasPermutationColumns.of_split hA (fun x => free (FreeColumn.products u n x)) p hp hp'
  intro i hi
  refine ⟨(crossing U (𝟙_ C) n i).inv, fun x => ?_⟩
  rw [transposition, dite_eq_left hi, free_products_crossing u n i hi]

/-- The sharp bound for split free columns. -/
theorem SplitFamily.card_le [Fintype ι] (hu : SplitFamily u) (hA : ¬ IsZero A) :
    (Fintype.card ι : ℝ) ≤ fusionFPDim ℂ U :=
  card_le_fpDim_of_permutationColumns (hu.permutationColumns hA)

/-- The finite algebra version of Lemma 2.1. -/
theorem card_le_of_mono [Fintype ι] (hA : ¬ IsZero A)
    (hm : Mono (biproduct.desc (f := fun _ : ι => A) (fun i => free (u i)))) :
    (Fintype.card ι : ℝ) ≤ fusionFPDim ℂ U := by
  let := FusionCategory.projective ℂ (⨁ fun _ : ι => A)
  let := injective_of_projective (⨁ fun _ : ι => A)
  have hs : IsSplitMono (biproduct.desc (f := fun _ : ι => A) (fun i => free (u i))) :=
    IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) _, Injective.comp_factorThru ..⟩
  exact ((splitFamily_iff u).mpr hs).card_le hA

end FreeColumn

end CatLib.Frobenius
