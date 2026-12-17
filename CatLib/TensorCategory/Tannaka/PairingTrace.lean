/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:44:16 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # Vector space traces from arbitrary exact pairings

For a finite-dimensional vector space `X`, closing `f : X → X` against
any exact pairing with `Y` computes `tr(f)`. No identification of `Y`
with the standard linear dual is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w
variable {k : Type w} [Field k] (X Y : ModuleCat.{w} k) [ExactPairing X Y]

/-- The evaluation of the closed string `η ≫ (f ⊗ 1) ≫ β ≫ ε` at `1`
equals the ordinary linear trace. -/
theorem linearTrace_pairing [FiniteDimensional k X] (f : X ⟶ X) :
    LinearMap.trace k X f.hom =
      (η_ X Y ≫ f ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y).hom (1 : k) := by
  let K := ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom).hom
  let R (t : X ⊗[k] Y) := K.comp (TensorProduct.mk k (X ⊗[k] Y) X t)
  have tri : R ((η_ X Y).hom (1 : k)) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have e := ExactPairing.evaluation_coevaluation X Y
    have h : η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = (λ_ X).hom := by
      rw [← Category.assoc (α_ X Y X).hom, ← Category.assoc, e]
      simp
    have hx := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) ((1:k) ⊗ₜ[k] x)
    change R ((η_ X Y).hom (1 : k)) x = (1:k) • x at hx
    exact hx.trans (one_smul k x)
  have calcTrace (t : X ⊗[k] Y) : LinearMap.trace k X (f.hom.comp (R t)) =
      (f ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y).hom t := by
    induction t with
    | tmul x y =>
      let b : X →ₗ[k] k := (ε_ X Y).hom.comp (TensorProduct.mk k Y X y)
      have e : f.hom.comp (R (x ⊗ₜ[k] y)) = b.smulRight (f.hom x) := by
        apply LinearMap.ext
        intro v
        change f.hom (b v • x) = b v • f.hom x
        exact map_smul _ _ _
      rw [e, LinearMap.trace_smulRight]
      rfl
    | add t u ht hu =>
      have e : R (t+u) = R t + R u := by simp only [R, map_add, LinearMap.comp_add]
      rw [e, LinearMap.comp_add, map_add, ht, hu, map_add]
  simpa only [tri, LinearMap.comp_id] using! calcTrace ((η_ X Y).hom (1 : k))

end CatLib
