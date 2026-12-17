/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:15:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorRadical
public import CatLib.FusionCategory.Symmetric.OperatorBound
public import CatLib.LinearAlgebra.FinitePairing

/-!
# Finite coordinates modulo a character radical

Rigidity reduces arbitrary tests on `X` to the single coevaluation
`𝟙 ⟶ X ⊗ Xᘁ`. The alternating tensor bound gives a finite system of
biorthogonal coordinates for every nonzero object of positive dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem.Character
open CategoryTheory MonoidalCategory OperatorFamily
set_option backward.isDefEq.respectTransparency false

section Pair
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C] {W : ℕ → C} {S : OperatorSystem k W} (χ : S.Character)
  (X : C) [HasRightDual X]

/-- Contract an `X`-parameter and an `Xᘁ`-parameter and evaluate the scalar. -/
def cupForm : OperatorFamily W X →ₗ[k] OperatorFamily W (Xᘁ : C) →ₗ[k] k :=
  LinearMap.mk₂ k (fun a b => χ.eval ((a.product b).pre (η_ X (Xᘁ))))
    (by intros; rw [add_product, add_pre, map_add])
    (by intros; rw [smul_product, smul_pre, map_smul])
    (by intros; rw [product_add, add_pre, map_add])
    (by intros; rw [product_smul, smul_pre, map_smul])

/-- Testing the right dual suffices, since every `𝟙 ⟶ X ⊗ Y`
is the coevaluation followed by `X ◁ f` for some `f : Xᘁ ⟶ Y`. -/
theorem equivalent_iff_cupForm {a b : OperatorFamily W X} :
    χ.Equivalent a b ↔ ∀ c ∈ S.space (Xᘁ : C), χ.cupForm X a c = χ.cupForm X b c := by
  refine ⟨fun h c hc => h c hc _, ?_⟩
  intro h Y c hc t
  let E := tensorLeftHomEquiv (𝟙_ C) X (Xᘁ) Y
  let f := (ρ_ (Xᘁ : C)).inv ≫ E.symm t
  have e : η_ X (Xᘁ) ≫ X ◁ f = t := by
    apply E.symm.injective
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, show f = _ from rfl]
    exact Iso.hom_inv_id_assoc _ _
  have eq := h _ (S.pre hc f)
  change χ.eval ((a.product (c.pre f)).pre (η_ X (Xᘁ))) =
    χ.eval ((b.product (c.pre f)).pre (η_ X (Xᘁ))) at eq
  rwa [pre_product_right, pre_product_right, pre_comp, pre_comp, e] at eq

/-- Biorthogonal families whose left entries span modulo the radical. -/
structure Coordinates where
  size : ℕ
  col : Fin size → OperatorFamily W X
  row : Fin size → OperatorFamily W (Xᘁ : C)
  col_mem (i) : col i ∈ S.space X
  row_mem (i) : row i ∈ S.space (Xᘁ : C)
  dual (i j) : χ.cupForm X (col i) (row j) = if i = j then 1 else 0
  expand (a : OperatorFamily W X) : a ∈ S.space X →
    ∃ r : Fin size → k, χ.Equivalent a (∑ i, r i • col i)

variable {χ X}

/-- The coefficient of `xⱼ` in a linear combination is its pairing with `yⱼ`. -/
theorem Coordinates.component (p : χ.Coordinates X) (r : Fin p.size → k) (j : Fin p.size) :
    χ.cupForm X (∑ i, r i • p.col i) (p.row j) = r j := by
  simp [map_sum, LinearMap.sum_apply, p.dual]

end Pair

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem k W} (χ : S.Character)

/-- Positive symmetry bounds the number of required columns by `dim X`. -/
theorem exists_coordinates_over (pos : IsPositiveSymmetricOver k C) (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ p : χ.Coordinates X, (p.size : ℝ) ≤ fusionFPDim k X := by
  obtain ⟨d,_,hd,e⟩ := pos.exists_dim_pos X hx
  let B := (χ.cupForm X).compl₁₂ (S.space X).subtype (S.space (Xᘁ : C)).subtype
  have bound (n : ℕ) (x : Fin n → S.space X) (y : Fin n → S.space (Xᘁ : C))
      (h : ∀ i j, B (x i) (y j) = if i = j then 1 else 0) : n ≤ d :=
    χ.paired_bound_over pos X d hd n (fun i => x i) (fun j => y j)
      (fun i => (x i).property) (fun i => (y i).property) h
  obtain ⟨n,x,y,le,dual,span⟩ := exists_finite_pairing B d bound
  refine ⟨⟨n, fun i => x i, fun i => y i, fun i => (x i).property,
    fun i => (y i).property, dual, ?_⟩, ?_⟩
  · intro a ha
    refine ⟨fun i => B ⟨a,ha⟩ (y i), (χ.equivalent_iff_cupForm X).mpr ?_⟩
    intro b hb
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact span ⟨a,ha⟩ ⟨b,hb⟩
  · rw [e]
    exact_mod_cast le

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem ℂ W} (χ : S.Character)

theorem exists_coordinates (pos : IsPositiveSymmetric C) (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ p : χ.Coordinates X, (p.size : ℝ) ≤ fusionFPDim ℂ X :=
  χ.exists_coordinates_over pos.toOver X hx

end CatLib.OperatorSystem.Character
