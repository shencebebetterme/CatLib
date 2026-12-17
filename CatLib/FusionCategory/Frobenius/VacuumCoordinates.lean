/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:01:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeFrame

/-! # Nonzero arrows in a single simple channel -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TreeFrame
open CategoryTheory MonoidalCategory Semisimple Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    {X : C} {n : I → Type} [∀ i, Fintype (n i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (i : I) (j : n i) (hj : ∀ t, t = j)

include hl hj

theorem unit_col (f : L i ⟶ X) (hf : f ≠ 0) :
    ∃ r : kˣ, f = (r : k) • a.col i j := by
  have h := congrArg (fun z => f ≫ z) a.total
  simp only [Preadditive.comp_sum, Category.comp_id] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Finset.sum_eq_single j] at h
    · rw [← Category.assoc] at h
      obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k (f ≫ a.row i j)
      rw [← hr,Linear.smul_comp,Category.id_comp] at h
      have hn : r ≠ 0 := fun e => hf (by rw [← h,e,zero_smul])
      exact ⟨Units.mk0 r hn,h.symm⟩
    · exact fun t _ ht => (ht (hj t)).elim
    · simp
  · intro u _ hu
    exact Finset.sum_eq_zero fun t _ => by
      rw [← Category.assoc, distinct k hl hu.symm (f ≫ a.row u t),zero_comp]
  · simp

theorem unit_row (f : X ⟶ L i) (hf : f ≠ 0) :
    ∃ r : kˣ, f = (r : k) • a.row i j := by
  have h := congrArg (fun z => z ≫ f) a.total
  simp only [Preadditive.sum_comp, Category.id_comp, Category.assoc] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Finset.sum_eq_single j] at h
    · obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k (a.col i j ≫ f)
      rw [← hr,Linear.comp_smul,Category.comp_id] at h
      have hn : r ≠ 0 := fun e => hf (by rw [← h,e,zero_smul])
      exact ⟨Units.mk0 r hn,h.symm⟩
    · exact fun t _ ht => (ht (hj t)).elim
    · simp
  · intro u _ hu
    exact Finset.sum_eq_zero fun t _ => by
      rw [distinct k hl hu (a.col u t ≫ f),comp_zero]
  · simp

end CatLib.Frobenius.TreeFrame
