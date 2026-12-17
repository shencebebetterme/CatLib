/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:42:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Diagonal
public import CatLib.FusionCategory.Frobenius.IntegralTensors

/-! # Matrix units from two fusion tree decompositions

Keep the path index sets independent of the chosen bases. The basis
of a Hom space pairs paths with the same simple output. The opposite
matrix units extract coordinates by trace, with one factor of that
simple object's dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {X Y : C} {n m : I → Type} [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]

structure TreeFrame [Preadditive C] (L : I → C) (X : C) (n : I → Type)
    [∀ i, Fintype (n i)] where
  col : ∀ i, n i → (L i ⟶ X)
  row : ∀ i, n i → (X ⟶ L i)
  diag : ∀ i j, col i j ≫ row i j = 𝟙 (L i)
  off : ∀ i j l, j ≠ l → col i j ≫ row i l = 0
  total : ∑ i, ∑ j, row i j ≫ col i j = 𝟙 X

namespace TreeFrame

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m)

abbrev Pairs (n m : I → Type) := Σ i, n i × m i

def unitMap (z : Pairs n m) : X ⟶ Y := a.row z.1 z.2.1 ≫ b.col z.1 z.2.2

def coord (z : Pairs n m) : (X ⟶ Y) →ₗ[k] k :=
  (simplePairing k (L z.1) Y (b.row z.1 z.2.2)).comp
    (Linear.comp (S := k) _ _ _ (a.col z.1 z.2.1))

theorem coord_apply (z : Pairs n m) (f : X ⟶ Y) :
    a.coord k b z f =
      simpleScalar k (L z.1) ((a.col z.1 z.2.1 ≫ f) ≫ b.row z.1 z.2.2) := rfl

omit [Fintype I] [IsAlgClosed k] in
include hl in
theorem distinct {i j : I} (h : i ≠ j) (f : L i ⟶ L j) : f = 0 := by
  by_contra ne
  let := isIso_of_hom_simple ne
  exact h (hl (SimpleClass.of_eq_iff.mpr ⟨asIso f⟩))

include hl in
theorem coord_unit (z t : Pairs n m) :
    a.coord k b z (a.unitMap k b t) = if z = t then 1 else 0 := by
  obtain ⟨i,j,l⟩ := z
  obtain ⟨i',j',l'⟩ := t
  rw [coord_apply,unitMap]
  dsimp only
  rw [← Category.assoc]
  by_cases h : i = i'
  · subst i'
    by_cases hj : j = j'
    · subst j'
      rw [a.diag,Category.id_comp]
      by_cases he : l = l'
      · subst l'
        rw [b.diag,ite_eq_left rfl]
        have e : (simpleScalar k (L i)).symm 1 = 𝟙 _ := one_smul k _
        rw [← e,LinearEquiv.apply_symm_apply]
      · rw [b.off _ _ _ (Ne.symm he),map_zero,ite_eq_right (by simp [he])]
    · rw [a.off _ _ _ hj,zero_comp,zero_comp,map_zero,ite_eq_right (by simp [hj])]
  · rw [distinct k hl h (a.col i j ≫ a.row i' j'),zero_comp,zero_comp,
      map_zero,ite_eq_right (by simp [h])]

include hl in
theorem reconstruct (f : X ⟶ Y) :
    ∑ z, a.coord k b z f • a.unitMap k b z = f := by
  have reduce (i : I) (j : n i) :
      ∑ l, a.coord k b ⟨i,j,l⟩ f • a.unitMap k b ⟨i,j,l⟩ = a.row i j ≫ a.col i j ≫ f := by
    have expand := congrArg (fun e => a.row i j ≫ ((a.col i j ≫ f) ≫ e)) b.total
    simp only [Preadditive.comp_sum,Category.comp_id] at expand
    rw [← expand,Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro l _
      simp only [coord_apply,unitMap]
      rw [← Category.assoc (a.col i j ≫ f),← simpleScalar_smul_id k
        ((a.col i j ≫ f) ≫ b.row i l),Linear.smul_comp,Linear.comp_smul,Category.id_comp,
        simpleScalar_smul_id]
    · intro i' _ hi
      apply Finset.sum_eq_zero
      intro l _
      rw [← Category.assoc (a.col i j ≫ f),distinct k hl hi.symm
        ((a.col i j ≫ f) ≫ b.row i' l),zero_comp,comp_zero]
    · simp
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type, reduce, ← Category.assoc, ← Preadditive.sum_comp,
    a.total, Category.id_comp]

end TreeFrame
end CatLib.Frobenius
