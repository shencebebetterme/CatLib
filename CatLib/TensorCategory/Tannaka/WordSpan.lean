/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:59:46 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.CoefficientStage

/-! # The additive span of word coefficients

A product of mixed coefficients is a coefficient on the tensor product.
Consequently any additive identity on a finite stage can be verified on
individual coefficients of tensor words.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [RightRigidCategory C] [EssentiallySmall.{u} C] [Abelian C]
  (F G : C ⥤ ModuleCat.{u} k) [F.Monoidal] [G.Monoidal]
  [HasColimit (mixedDual F G)] [PreservesFiniteLimits F]

/-- Finite sums of coefficients of tensor words. -/
inductive WordSum (s : Finset C) : Mixed F G → Prop
  | single {X : C} (h : Word s X) (x : F.obj X) (φ : Dual k (G.obj X)) :
      WordSum s (mixedCoeff F G X x φ)
  | add {a b} : WordSum s a → WordSum s b → WordSum s (a + b)

theorem WordSum.mul {s : Finset C} {a b : Mixed F G}
    (ha : WordSum F G s a) (hb : WordSum F G s b) : WordSum F G s (a * b) := by
  induction ha with
  | add _ _ h j => rw [add_mul]; exact h.add j
  | single hx x φ =>
    induction hb with
    | add _ _ h j => rw [mul_add]; exact h.add j
    | single hy y ψ => rw [coeff_mul]; exact .single (hx.tensor hy) _ _

theorem wordSum_of_mem {s : Finset C} {a : Mixed F G}
    (ha : a ∈ stage F G s) : WordSum F G s a := by
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨X,hX,x,φ,rfl⟩ := h
    exact .single (.letter hX) x φ
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, one_eq, ← map_smul]
    exact .single (.unit s) _ _
  | add _ _ _ _ h j => exact h.add j
  | mul _ _ _ _ h j => exact h.mul F G j

variable [Linear k C] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  [∀ X, FiniteDimensional k (G.obj X)]

/-- A coefficient in the algebra of a finite stage. -/
def point {s : Finset C} {X : C} (h : Word s X) (x : F.obj X) (φ : Dual k (G.obj X)) :
    stage F G s := ⟨mixedCoeff F G X x φ, contains_word F G s h x φ⟩

theorem point_mul {s : Finset C} {X Y : C} (hx : Word s X) (hy : Word s Y)
    (x : F.obj X) (y : F.obj Y) (φ : Dual k (G.obj X)) (ψ : Dual k (G.obj Y)) :
    point F G hx x φ * point F G hy y ψ =
      point F G (hx.tensor hy) (tensorVector F X Y x y) (tensorForm G X Y φ ψ) :=
  Subtype.ext (coeff_mul F G X Y x y φ ψ)

/-- Additive induction in the stage itself. -/
theorem stage_induction {s : Finset C} {P : stage F G s → Prop}
    (single : ∀ X (h : Word s X) x φ, P (point F G h x φ))
    (add : ∀ a b, P a → P b → P (a + b)) (a : stage F G s) : P a := by
  have aux {z} (hz : WordSum F G s z) : ∃ h : z ∈ stage F G s, P ⟨z,h⟩ := by
    induction hz with
    | single h x φ => exact ⟨contains_word F G s h x φ, single _ h x φ⟩
    | add _ _ h j =>
      obtain ⟨ha,u⟩ := h
      obtain ⟨hb,v⟩ := j
      exact ⟨(stage F G s).add_mem ha hb, add _ _ u v⟩
  exact (aux (wordSum_of_mem F G a.property)).choose_spec

end CatLib.MatrixCoefficient.Mixed
