/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:25:44 +08:00
-/
import CatLib.FusionCategory.CondensableIndex
import CatLib.Models.FiniteGroupRepresentations.Etale

/-! # Index and termination tests for towers of étale algebras -/

open CatLib CategoryTheory CatLib.CondensableAlgebraClass CatLib.FiniteGroupRepresentations
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    {x y : CondensableAlgebraClass k C}

example (h : x < y) : IsIntegral ℤ (x.fpIndex y) ∧ 2 ≤ x.fpIndex y :=
  ⟨fpIndex_isIntegral h.le,two_le_fpIndex h⟩

example {A B : C} [MonObj A] [MonObj B] (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B) (u : A ⟶ B) [IsMonHom u]
    {m n : ℕ} (a : fusionFPDim k A = m) (b : fusionFPDim k B = n) : m ∣ n :=
  fpDim_dvd ((of_le_of_iff ha hb).mpr ⟨u,inferInstance⟩) a b

example (x : CondensableAlgebraClass k C) : ∃ y, x ≤ y ∧ IsMax y :=
  exists_maximal_ge x

example (n : ℕ) (c : ℕ → CondensableAlgebraClass k C)
    (h : ∀ i, i < n → c i < c (i+1)) : 2 ^ n ≤ fusionGlobalFPDim (C := C) k :=
  chain_bound c h

example {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]
    {H K : Subgroup G} (h : H ≤ K) :
    (cosetClass k K).fpIndex (cosetClass k H) = H.relIndex K := by
  rw [fpIndex,fpDim_cosetClass,fpDim_cosetClass]
  have hk : (K.index : ℝ) ≠ 0 := by exact_mod_cast K.index_ne_zero_of_finite
  rw [div_eq_iff hk,← Nat.cast_mul,Subgroup.relIndex_mul_index h]
