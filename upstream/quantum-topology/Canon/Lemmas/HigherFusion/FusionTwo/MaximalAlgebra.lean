/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A connected étale algebra of largest dimension in a braided fusion category.
-/
public import Canon.Lemmas.Bimod.Ambient
public import Canon.Lemmas.CategoryTheory.KaroubiMonoidalExtension
public import Canon.Lemmas.DrinfeldCenter.Transport
public import Canon.Lemmas.TensorCat.ActionAdjunction
public import Canon.Lemmas.TensorCat.FPdimCatLowerBound
public import Canon.Lemmas.TensorCat.LocalBridge.Functor
public import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
public import Canon.Lemmas.TensorCat.RevBraided
public import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim
public import Canon.TensorCat.ModuleCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
/-! # A largest connected étale algebra -/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace HigherFusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A connected étale algebra has at most the dimension of the category. -/
theorem FPdim_le_FPdimCat_of_isCondensable {A : C} [MonObj A] (hA : IsCondensable k A) :
    FPdim A ≤ FPdimCat k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsCommMonObj A := hA.1
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  rw [← ProjMod.FPdimCat_mul_FPdim k (A := A)]
  exact le_mul_of_one_le_left (FrobeniusPerron.FPdim_nonneg A)
    (one_le_FPdimCat_of_isFusion k (ProjMod A))

/-- **Some connected étale algebra has the largest dimension.** -/
theorem exists_isCondensable_maximal :
    ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧
      ∀ (B : C) [MonObj B], IsCondensable k B → FPdim B ≤ FPdim A := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let S : Set ℝ := {r | ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧ FPdim A = r}
  have hS : S.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (FPdimCat k C)
    let val : (SimpleClass C → Fin (N + 1)) → ℝ := fun m =>
      ∑ x : SimpleClass C, ((m x : ℕ) : ℝ) * FPdim x.out
    refine (Set.finite_range val).subset ?_
    rintro _ ⟨A, _, hA, rfl⟩
    have h₁ : ∀ x : SimpleClass C, 1 ≤ FPdim x.out := fun x =>
      FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _)
    have he := FrobeniusPerron.FPdim_eq_sum_finrank_mul k A
    have hb : ∀ x : SimpleClass C, Module.finrank k (x.out ⟶ A) < N + 1 := fun x => by
      have h₂ : (Module.finrank k (x.out ⟶ A) : ℝ) * FPdim x.out ≤ FPdim A := by
        rw [he]
        exact Finset.single_le_sum
          (f := fun y : SimpleClass C => (Module.finrank k (y.out ⟶ A) : ℝ) * FPdim y.out)
          (fun y _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (h₁ y)))
          (Finset.mem_univ x)
      have h₃ : (Module.finrank k (x.out ⟶ A) : ℝ) ≤ N :=
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (h₁ x)).trans
          (h₂.trans ((FPdim_le_FPdimCat_of_isCondensable k hA).trans hN))
      exact Nat.lt_succ_of_le (by exact_mod_cast h₃)
    exact ⟨fun x => ⟨_, hb x⟩, he.symm⟩
  have hne : S.Nonempty := by
    refine ⟨_, 𝟙_ C, inferInstance, ⟨inferInstance, ⟨(λ_ (𝟙_ C)).inv, ?_, ?_, ?_⟩,
      ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
        IsFusion.unit_end).trans (End.linearEquiv (R := k))).finrank_eq.symm.trans (Module.finrank_self k)⟩, rfl⟩
    · simp
    · simp
      monoidal_coherence
    · simp
      monoidal_coherence
  obtain ⟨A, _, hA, hr⟩ := hne.csSup_mem hS
  exact ⟨A, inferInstance, hA, fun B _ hB =>
    hr ▸ le_csSup hS.bddAbove ⟨B, inferInstance, hB, rfl⟩⟩

end HigherFusion
