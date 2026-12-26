/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A connected étale algebra of largest dimension in a braided fusion category.
-/
public import CatLib.TensorCategory.Bimodule.Ambient
public import CatLib.CategoryTheory.KaroubiMonoidalExtension
public import CatLib.TensorCategory.Center.Transport
public import CatLib.TensorCategory.ActionAdjunction
public import CatLib.TensorCategory.FPdimCatLowerBound
public import CatLib.TensorCategory.LocalBridge.Functor
public import CatLib.TensorCategory.LocalModule.MonoidalLinear
public import CatLib.TensorCategory.RevBraided
public import CatLib.FusionCategory.Witt.CondensationFPdim
public import CatLib.TensorCategory.ModuleCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
open CatLib
/-! # A largest connected étale algebra -/

open CategoryTheory MonoidalCategory CatLib.TensorCategory

universe w v u

namespace CatLib.TwoCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C]

/-- A connected étale algebra has at most the dimension of the category. -/
theorem FPdim_le_FPdimCat_of_isCondensable {A : C} [MonObj A] (hA : IsCondensable k A) :
    FPdim A ≤ fusionGlobalFPDim (C := C) k := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsCommMonObj A := hA.1
  have : AdmitsFusion k (ProjMod A) := ProjMod.isFusion k hA
  rw [← ProjMod.FPdimCat_mul_FPdim k (A := A)]
  exact le_mul_of_one_le_left (FrobeniusPerron.FPdim_nonneg A)
    (one_le_FPdimCat_of_isFusion k (ProjMod A))

/-- **Some connected étale algebra has the largest dimension.** -/
theorem exists_isCondensable_maximal :
    ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧
      ∀ (B : C) [MonObj B], IsCondensable k B → FPdim B ≤ FPdim A := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let S : Set ℝ := {r | ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧ FPdim A = r}
  have hS : S.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (fusionGlobalFPDim (C := C) k)
    let val : (SimpleClass C → Fin (N + 1)) → ℝ := fun m =>
      ∑ x : SimpleClass C, ((m x : ℕ) : ℝ) * FPdim x.rep
    refine (Set.finite_range val).subset ?_
    rintro _ ⟨A, _, hA, rfl⟩
    have h₁ : ∀ x : SimpleClass C, 1 ≤ FPdim x.rep := fun x =>
      FrobeniusPerron.one_le_FPdim k x.rep (Simple.not_isZero _)
    have he := FrobeniusPerron.FPdim_eq_sum_finrank_mul k A
    have hb : ∀ x : SimpleClass C, Module.finrank k (x.rep ⟶ A) < N + 1 := fun x => by
      have h₂ : (Module.finrank k (x.rep ⟶ A) : ℝ) * FPdim x.rep ≤ FPdim A := by
        rw [he]
        exact Finset.single_le_sum
          (f := fun y : SimpleClass C => (Module.finrank k (y.rep ⟶ A) : ℝ) * FPdim y.rep)
          (fun y _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (h₁ y)))
          (Finset.mem_univ x)
      have h₃ : (Module.finrank k (x.rep ⟶ A) : ℝ) ≤ N :=
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (h₁ x)).trans
          (h₂.trans ((FPdim_le_FPdimCat_of_isCondensable k hA).trans hN))
      exact Nat.lt_succ_of_le (by exact_mod_cast h₃)
    exact ⟨fun x => ⟨_, hb x⟩, he.symm⟩
  have hne : S.Nonempty := by
    refine ⟨_, 𝟙_ C, inferInstance, ⟨inferInstance, ⟨(λ_ (𝟙_ C)).inv, ?_, ?_, ?_⟩,
      ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
        AdmitsTensor.unit_scalars).trans (End.linearEquiv (R := k))).finrank_eq.symm.trans (Module.finrank_self k)⟩, rfl⟩
    · simp
    · simp
      monoidal_coherence
    · simp
      monoidal_coherence
  obtain ⟨A, _, hA, hr⟩ := hne.csSup_mem hS
  exact ⟨A, inferInstance, hA, fun B _ hB =>
    hr ▸ le_csSup hS.bddAbove ⟨B, inferInstance, hB, rfl⟩⟩

end CatLib.TwoCategory
