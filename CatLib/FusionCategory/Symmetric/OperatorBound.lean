/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:09:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorExterior
public import CatLib.FusionCategory.Symmetric.PositiveOver

/-!
# A dimension bound from biorthogonal operator families

In a positive symmetric fusion category a character of commuting operators
has at most `dim(X)` biorthogonal pairs of type `X,Xᘁ`. Pairing the
alternating word with the corresponding dual word gives determinant one.
On the other hand `⋀ⁿ X` vanishes for `n > dim X`.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §9.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem.Character
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem k W} (χ : S.Character)

/-- A rank-`n` pairing of operators via `e : 𝟙 ⟶ X ⊗ Y` forces `n ≤ dim X`. -/
theorem pairing_bound_over (h : IsPositiveSymmetricOver k C) (X Y : C) (e : 𝟙_ C ⟶ X ⊗ Y)
    (d : ℕ) (hd : symmetricDimension k X = d) (n : ℕ)
    (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W Y)
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre e) = if i = j then 1 else 0) :
    n ≤ d := by
  by_contra! hlt
  exact χ.antisymmetrizer_ne_zero e n (by exact_mod_cast n.factorial_ne_zero)
    x y hx hy hxy (h.antisymmetrizer_eq_zero X hd hlt)

/-- If `χ(⟨xᵢ,yⱼ⟩) = δᵢⱼ` with `yⱼ` of type `Xᘁ`, the family has size at most `dim X`. -/
theorem paired_bound_over (h : IsPositiveSymmetricOver k C) (X : C) (d : ℕ)
    (hd : symmetricDimension k X = d) (n : ℕ)
    (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W (Xᘁ))
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre (η_ X (Xᘁ))) = if i = j then 1 else 0) :
    n ≤ d :=
  χ.pairing_bound_over h X (Xᘁ) (η_ X (Xᘁ)) d hd n x y hx hy hxy

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem ℂ W} (χ : S.Character)

theorem pairing_bound (h : IsPositiveSymmetric C) (X Y : C) (e : 𝟙_ C ⟶ X ⊗ Y)
    (d : ℕ) (hd : symmetricDimension ℂ X = d) (n : ℕ)
    (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W Y)
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre e) = if i = j then 1 else 0) :
    n ≤ d :=
  χ.pairing_bound_over h.toOver X Y e d hd n x y hx hy hxy

theorem paired_bound (h : IsPositiveSymmetric C) (X : C) (d : ℕ)
    (hd : symmetricDimension ℂ X = d) (n : ℕ)
    (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W (Xᘁ))
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre (η_ X (Xᘁ))) = if i = j then 1 else 0) :
    n ≤ d :=
  χ.paired_bound_over h.toOver X d hd n x y hx hy hxy

end CatLib.OperatorSystem.Character
