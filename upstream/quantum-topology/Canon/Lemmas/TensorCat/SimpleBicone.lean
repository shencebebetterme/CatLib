/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite direct sums of simple objects: closure properties and the Jordan–Hölder induction.
-/
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! # Finite direct sums of simple objects -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

end ZeroMorphisms

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

end Preadditive

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite direct sum of simple objects whose endomorphisms are exactly the scalars is
simple: among the simple summands there is one (else the identity is zero) and only one
(else two of the projections onto summands are non-zero scalars with product zero). -/
theorem simple_of_exists_bicone_simple_of_bijective {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hb : Function.Bijective (algebraMap k (End X))) : Simple X := by
  classical
  obtain ⟨n, S, b, hS, ⟨hbl⟩, ⟨e⟩⟩ := h
  -- the idempotent of `X` cut out by the `i`-th summand
  let p : Fin n → (X ⟶ X) := fun i => e.hom ≫ b.π i ≫ b.ι i ≫ e.inv
  have hp_ne : ∀ i, p i ≠ 0 := by
    intro i h0
    have h1 : b.ι i ≫ e.inv ≫ p i ≫ e.hom ≫ b.π i = 𝟙 (S i) := by
      simp [p]
    rw [h0] at h1
    simp only [zero_comp, comp_zero] at h1
    exact id_nonzero (S i) h1.symm
  have hp_mul : ∀ i j, i ≠ j → p i ≫ p j = 0 := by
    intro i j hij
    simp only [p, Category.assoc, Iso.inv_hom_id_assoc]
    rw [bicone_ι_π_ne_assoc b hij]
    simp
  have hsum : ∑ i, p i = 𝟙 X := by
    have := IsBilimit.total hbl
    calc ∑ i, p i = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          simp only [p, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 X := by rw [this]; simp
  -- at most one summand
  have hsub : ∀ i j : Fin n, i = j := by
    intro i j
    by_contra hij
    obtain ⟨a, ha⟩ := hb.2 (End.of (p i))
    obtain ⟨c, hc⟩ := hb.2 (End.of (p j))
    have h0 : algebraMap k (End X) (c * a) = algebraMap k (End X) 0 := by
      rw [map_mul, map_zero, ha, hc]
      exact End.ext (hp_mul i j hij)
    rcases mul_eq_zero.mp (hb.1 h0) with h | h
    · exact hp_ne j (congrArg End.asHom (hc.symm.trans (by rw [h,map_zero]; rfl)))
    · exact hp_ne i (congrArg End.asHom (ha.symm.trans (by rw [h,map_zero]; rfl)))
  -- at least one summand
  have hne : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exfalso
      have h1 : (𝟙 X : X ⟶ X) = 0 := by rw [← hsum]; simp
      have h2 : algebraMap k (End X) 1 = algebraMap k (End X) 0 := by
        rw [map_one, map_zero]; exact End.ext h1
      exact one_ne_zero (hb.1 h2)
    · exact h0
  let i₀ : Fin n := ⟨0, hne⟩
  have hid : e.hom ≫ b.π i₀ ≫ b.ι i₀ ≫ e.inv = 𝟙 X := by
    rw [← hsum]
    have : (Finset.univ : Finset (Fin n)) = {i₀} := by
      ext i; simpa using hsub i i₀
    rw [this, Finset.sum_singleton]
  have := hS i₀
  refine Simple.of_iso (Y := S i₀) ⟨e.hom ≫ b.π i₀, b.ι i₀ ≫ e.inv, ?_, ?_⟩
  · simpa using hid
  · simp

end Linear

end TensorCat
