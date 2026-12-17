/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:01:10 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.PowerBound
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Order-four symmetries of a multiplicity-free branch -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem injective_orbit_four {M : Type*} [Monoid M] {a b : M}
    (four : a ^ 4 = 1) (move : a ^ 2 * b ≠ b) :
    Function.Injective (fun k : Fin 4 => a ^ k.val * b) := by
  have loop : a * (a * (a * (a * b))) = b := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← sq, ← pow_succ, ← pow_succ, four, one_mul]
  have n₂ : a * (a * b) ≠ b := by rwa [← mul_assoc, ← sq]
  have n₁ : a * b ≠ b := fun h => n₂ (by rw [h, h])
  have n₃ : a * (a * (a * b)) ≠ b := fun h => n₁ (by rwa [h] at loop)
  have n₁₂ : a * b ≠ a * (a * b) := fun h => n₂ (by rwa [← h, ← h] at loop)
  have n₁₃ : a * b ≠ a * (a * (a * b)) := fun h => n₂ (by rwa [← h] at loop)
  have n₂₃ : a * (a * b) ≠ a * (a * (a * b)) := fun h => n₃ (by rwa [← h] at loop)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, mul_assoc, n₁, n₂, n₃, n₁₂, n₁₃, n₂₃,
      Ne.symm n₁, Ne.symm n₂, Ne.symm n₃, Ne.symm n₁₂, Ne.symm n₁₃, Ne.symm n₂₃]

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (g : (Skeleton C)ˣ)
local notation "X" => Functor.obj (fromSkeleton C) (Units.val g)
local notation "U" => Functor.obj (fromSkeleton C) (Units.val (g ^ 2))

private theorem orbit_pos (P V : C) [Simple V] (f : V ⟶ P) (hf : f ≠ 0)
    (spin : X ⊗ P ≅ P) (k : ℕ) :
    ∃ i : SimpleClass C, toSkeleton i.rep = g.val ^ k * toSkeleton V ∧
      0 < Module.finrank ℂ (i.rep ⟶ P) := by
  let Y := (fromSkeleton C).obj (g ^ k).val
  let := (invertibleRepresentative (g ^ k)).isEquivalence_tensorLeft
  let : Simple (Y ⊗ V) := simple_obj (tensorLeft Y) V
  have hY : toSkeleton Y = g.val ^ k := toSkeleton_fromSkeleton_obj _
  let e := SimpleClass.repOfIso (Y ⊗ V)
  refine ⟨.of (Y ⊗ V), ?_, ?_⟩
  · rw [toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩, Skeleton.toSkeleton_tensorObj, hY]
  have stab : g.val * toSkeleton P = toSkeleton P := by
    simpa only [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj] using
      toSkeleton_eq_toSkeleton_iff.mpr ⟨spin⟩
  have fixed (n : ℕ) : g.val ^ n * toSkeleton P = toSkeleton P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, stab, ih]
  obtain ⟨d⟩ : Nonempty (Y ⊗ P ≅ P) := toSkeleton_eq_toSkeleton_iff.mp (by
    rw [Skeleton.toSkeleton_tensorObj, hY, fixed])
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e.hom ≫ Y ◁ f ≫ d.hom, ?_⟩
  intro eq
  apply hf
  apply (tensorLeft Y).map_injective
  rw [Functor.map_zero]
  apply (cancel_mono d.hom).mp
  apply (cancel_epi e.hom).mp
  simpa using eq

/-- The square fixes every constituent when a branch of norm below four
is fixed by an object of order four. -/
theorem square_fixes_simple (hg : orderOf g = 4) {P V : C} [Simple V]
    (spin : X ⊗ P ≅ P) (small : Module.finrank ℂ (P ⟶ P) < 4)
    (f : V ⟶ P) (hf : f ≠ 0) : Nonempty (V ⊗ U ≅ V) := by
  suffices h : g.val ^ 2 * toSkeleton V = toSkeleton V by
    obtain ⟨e⟩ : Nonempty (U ⊗ V ≅ V) := toSkeleton_eq_toSkeleton_iff.mp (by
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj]; exact h)
    exact ⟨(β_ V U) ≪≫ e⟩
  by_contra move
  let := SimpleClass.fintype ℂ C
  have four : g.val ^ 4 = 1 := congrArg Units.val (hg ▸ pow_orderOf_eq_one g : g ^ 4 = 1)
  choose p hp pos using orbit_pos g P V f hf spin
  let r : Fin 4 → SimpleClass C := fun k => p k.val
  have inj : Function.Injective r := by
    intro i j he
    apply injective_orbit_four four move
    dsimp only
    rw [← hp, ← hp]
    exact congrArg (fun x : SimpleClass C => toSkeleton x.rep) he
  apply small.not_ge
  rw [← sum_multiplicity_sq]
  calc
    4 = ∑ _ : Fin 4, 1 := by simp
    _ ≤ ∑ k : Fin 4, Module.finrank ℂ ((r k).rep ⟶ P) ^ 2 :=
      Finset.sum_le_sum fun k _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (pos k.val).ne')
    _ = ∑ i ∈ Finset.univ.image r, Module.finrank ℂ (i.rep ⟶ P) ^ 2 :=
      (Finset.sum_image (s := Finset.univ) (f := fun i : SimpleClass C =>
        Module.finrank ℂ (i.rep ⟶ P) ^ 2) inj.injOn).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- The action of the square respects all endomorphisms. On each simple
constituent the endomorphism acts by the same scalar before and after tensoring. -/
theorem square_intertwines (hg : orderOf g = 4) {P : C}
    (spin : X ⊗ P ≅ P) (small : Module.finrank ℂ (P ⟶ P) < 4)
    (u : P ⊗ U ⟶ P) (z : P ⟶ P) : z ▷ U ≫ u = u ≫ z := by
  let := SimpleClass.fintype ℂ C
  apply Semisimple.map_ext_simple (tensorRight U) (IsMultifusionCategory.semisimple (k := ℂ) P)
  intro i f
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨e⟩ := square_fixes_simple g hg spin small f hf
  have one : Module.finrank ℂ (i.rep ⟶ P) = 1 := by
    have pos : 0 < Module.finrank ℂ (i.rep ⟶ P) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hf⟩
    have le : Module.finrank ℂ (i.rep ⟶ P) ^ 2 ≤ Module.finrank ℂ (P ⟶ P) := by
      rw [← sum_multiplicity_sq]
      exact Finset.single_le_sum (f := fun j : SimpleClass C =>
        Module.finrank ℂ (j.rep ⟶ P) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    nlinarith
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one one hf (f ≫ z)
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one one hf (e.inv ≫ f ▷ U ≫ u)
  change f ▷ U ≫ z ▷ U ≫ u = f ▷ U ≫ u ≫ z
  rw [← comp_whiskerRight_assoc, ← ha, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  apply (cancel_epi e.inv).mp
  rw [Linear.comp_smul, ← Category.assoc (f ▷ U), ← Category.assoc e.inv _ z, ← hb, Linear.smul_comp,
    ← ha, smul_comm]

end CatLib.ModularHeight
