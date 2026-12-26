/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Decompositions of semisimple module categories into two module subcategories.
-/
public import Canon.Lemmas.DrinfeldCenter.Regular
public import Canon.Lemmas.TensorCat.ActionAdjunction
public import Canon.Lemmas.TensorCat.FPdimValues
public import Canon.TensorCat.ModuleCategory
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section
/-! # Decompositions of a module category -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

section Fusion

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The Frobenius–Perron dimension of a fusion category is positive: it is at least the
square of the dimension of the unit object. -/
theorem FPdimCat_pos [IsAlgClosed k] : 0 < FPdimCat k C := by
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  unfold FPdimCat
  rw [finsum_eq_sum_of_fintype]
  have hle : FPdim (SimpleClass.mk (𝟙_ C)).out ^ 2 ≤ ∑ a : SimpleClass C, FPdim a.out ^ 2 :=
    Finset.single_le_sum (f := fun a : SimpleClass C => FPdim a.out ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ _)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  rw [FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_unit k, one_pow] at hle
  exact lt_of_lt_of_le one_pos hle

variable {C} in
include k in
/-- In a fusion category the Frobenius–Perron dimension of a direct sum of finitely many
objects is the sum of the dimensions of the summands. -/
theorem FPdim_bicone {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit) :
    FPdim b.pt = ∑ i, FPdim (S i) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  exact AdditiveOnShortExact.map_bicone (FPdim : C → ℝ)
    (fun _ hS => FrobeniusPerron.FPdim_shortExact k hS) b hb

end Fusion

end TensorCat
