/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:45:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildTuples

/-! # The value of a Hochschild cochain on a matrix-coefficient word -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.Words
open CategoryTheory MonoidalCategory Opposite
set_option backward.isDefEq.respectTransparency false
local notation "Word" => DavydovYetter.Multilinear.Word
universe v l
variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E] [MonoidalCategory E]
  {T : DeligneTensorProduct.{v,max (v+1) l} k C D E} {V : Dᵒᵖ ⥤ C} {A : E} (h : T.HomKernel A V)

/-- Tensor the matrix coefficients of an ordered tuple. -/
def coefficientWord : (n : ℕ) → (w : Word D n) → diagonalProduct T V n w ⟶ tensorPowerObject A n
  | 0, _ => 𝟙 _
  | n+1, w => h.coefficient w.1 ⊗ₘ coefficientWord n w.2

theorem components_restrict {B : Type*} [Category* B] {Z : B} (n : ℕ) (L : E ⥤ B)
    (f : L.obj (tensorPowerObject A n) ⟶ Z) (w : Word D n) :
    components Z n L (restrict h n L f) w = L.map (coefficientWord h n w) ≫ f := by
  induction n generalizing L with
  | zero => change f = L.map (𝟙 _) ≫ f; simp
  | succ n ih =>
    let K := T.tensor.obj.obj (V.obj (op w.1),w.1)
    change components Z n (tensorLeft K ⋙ L) (restrict h n _ _) w.2 = _
    rw [ih]
    change L.map (K ◁ coefficientWord h n w.2) ≫ L.map (h.coefficient w.1 ▷ _) ≫ f =
      L.map (h.coefficient w.1 ⊗ₘ coefficientWord h n w.2) ≫ f
    rw [← Category.assoc,← L.map_comp,MonoidalCategory.tensorHom_def']

end CatLib.InternalHochschild.Words
