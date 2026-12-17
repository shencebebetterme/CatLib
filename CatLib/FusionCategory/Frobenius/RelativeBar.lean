/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:54:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SplitComparison
import Mathlib.Tactic.Abel

/-! # The bar contraction for separable coefficients

A section of the last action that respects both outer actions contracts
the augmented bar resolution in bimodules. This applies over the local
base ring in Lemma 2.4. The distinction from absolute Hochschild homology
over the ground field matters for the localization comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    (P : Bimod (Mon.mk B) (Mon.mk B))

variable (s : P ⟶ step B P) (hs : s ≫ last B P = 𝟙 P)

/-- The coefficient section extended along the remaining bar slots. -/
def extra : (n : ℕ) → word B P n ⟶ word B P (n + 1)
  | 0 => s
  | n + 1 => (stepFunctor B).map (extra n)

theorem extra_succ (n : ℕ) :
    extra B P s (n + 1) = (stepFunctor B).map (extra B P s n) := rfl

variable [Preadditive C] [MonoidalPreadditive C]
attribute [local instance] bimodPreadditive

include hs in
theorem extra_zero : extra B P s 0 ≫ d B P 0 = 𝟙 _ := by
  rw [d_zero]
  exact hs

include hs in
/-- This homotopy is bimodule linear in every degree. -/
theorem extra_contraction (n : ℕ) :
    d B P n ≫ extra B P s n + extra B P s (n + 1) ≫ d B P (n + 1) = 𝟙 _ := by
  have t (i : ℕ) :
      extra B P s (i + 1) ≫ d B P (i + 1) =
        (stepFunctor B).map (extra B P s i ≫ d B P i) +
          (-1 : ℤ) ^ (i + 1) • (last B (word B P i) ≫ extra B P s i) := by
    rw [extra_succ, d_succ B P i, Preadditive.comp_add, Preadditive.comp_zsmul,
      ← last_natural, Functor.map_comp]
  have cancel {A : Bimod (Mon.mk B) (Mon.mk B)} (u v w : A ⟶ A) :
      u + v + (w + -v) = u + w := by abel
  induction n with
  | zero =>
    rw [t, extra_zero B P s hs, (stepFunctor B).map_id, pow_one, neg_one_zsmul, d_zero]
    have hzero {A : Bimod (Mon.mk B) (Mon.mk B)} (u v : A ⟶ A) : u + (v + -u) = v := by abel
    exact hzero _ _
  | succ n ih =>
    rw [t, d_succ B P n, extra_succ B P s n, Preadditive.add_comp, Preadditive.zsmul_comp,
      ← Functor.map_comp, pow_succ _ (n + 1), mul_neg_one, neg_smul]
    rw [extra_succ B P s n] at ih
    have h := congrArg (stepFunctor B).map ih
    rw [Functor.map_add, (stepFunctor B).map_id] at h
    rw [d_succ B P n] at h
    exact (cancel _ _ _).trans h

/-- A splitting of the augmented bar complex within bimodules. -/
def Contractible : Prop :=
  ∃ h : (n : ℕ) → word B P n ⟶ word B P (n + 1),
    h 0 ≫ d B P 0 = 𝟙 _ ∧
    ∀ n, d B P n ≫ h n + h (n + 1) ≫ d B P (n + 1) = 𝟙 _

theorem contractible_iff_split : Contractible B P ↔ IsSplitEpi (last B P) := by
  constructor
  · rintro ⟨h,h₀,_⟩
    rw [d_zero] at h₀
    exact IsSplitEpi.mk' ⟨h 0,h₀⟩
  · intro h
    exact ⟨extra B P (section_ _), extra_zero B P _ (IsSplitEpi.id _),
      extra_contraction B P _ (IsSplitEpi.id _)⟩

theorem contractible_iff_separable :
    Contractible B (Bimod.regular (Mon.mk B)) ↔ IsSeparableAlgebraObject B :=
  (contractible_iff_split B _).trans (separable_iff_split B).symm

/-- After any additive functor, each cycle of positive degree has
an explicit boundary preimage. -/
theorem Contractible.boundary (h : Contractible B P) {E : Type*} [Category* E]
    [Preadditive E] (F : Bimod (Mon.mk B) (Mon.mk B) ⥤ E) [F.Additive]
    (n : ℕ) {Y : E} (x : Y ⟶ F.obj (word B P (n + 1)))
    (hx : x ≫ F.map (d B P n) = 0) :
    ∃ y : Y ⟶ F.obj (word B P (n + 1 + 1)), y ≫ F.map (d B P (n + 1)) = x := by
  obtain ⟨t, _, ht⟩ := h
  refine ⟨x ≫ F.map (t (n + 1)), ?_⟩
  have eq := congrArg (fun f => x ≫ F.map f) (ht n)
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, F.map_id, Preadditive.comp_add,
    ← Category.assoc, hx, zero_comp, zero_add, Category.comp_id, ← Category.assoc] at eq
  exact eq

end CatLib.Frobenius.Hochschild.Bar
