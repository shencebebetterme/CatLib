/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:07:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildFaces
public import CatLib.TensorCategory.Module.HochschildWordEvaluation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Appending the last factor to a word of matrix coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory Opposite
set_option backward.isDefEq.respectTransparency false
local notation "Word" => DavydovYetter.Multilinear.Word
universe v l
variable {E : Type*} [Category* E] [MonoidalCategory E]

theorem splitLast_zero (A : Mon E) :
    (splitLast A 0).hom = (ρ_ A.X).hom ≫ (λ_ A.X).inv := rfl

theorem splitLast_succ (A : Mon E) (n : ℕ) :
    (splitLast A (n+1)).hom = A.X ◁ (splitLast A n).hom ≫ (α_ A.X (power A n) A.X).inv := by
  change A.X ◁ (trim A n).hom ≫ ((𝟙 A.X ⊗ₘ (freeIso A n).inv.f) ≫ _) = _
  rw [id_tensorHom, ← Category.assoc, ← whiskerLeft_comp]
  rfl

namespace Words
/-- Append a final object to an ordered tuple. -/
def snoc {I : Type*} : (n : ℕ) → Word I n → I → Word I (n+1)
  | 0, _, x => (x,PUnit.unit)
  | n+1, w, x => (w.1,snoc n w.2 x)

variable {k : Type l} [Field k] {C D B : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} B]
  [Abelian C] [Abelian D] [Abelian B] [Linear k C] [Linear k D] [Linear k B] [MonoidalCategory B]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D B) (V : Dᵒᵖ ⥤ C)
local notation "K" => fun x => T.tensor.obj.obj (V.obj (op x),x)

/-- Reassociate an exterior word to expose its final coefficient. -/
def splitWord : (n : ℕ) → (w : Word D n) → (x : D) →
    diagonalProduct T V (n+1) (snoc n w x) ≅ diagonalProduct T V n w ⊗ K x
  | 0, _, x => ρ_ (K x) ≪≫ (λ_ (K x)).symm
  | n+1, w, x => whiskerLeftIso (K w.1) (splitWord n w.2 x) ≪≫ (α_ _ _ _).symm

variable {T V} {A : Mon B} (h : T.HomKernel A.X V)

/-- Splitting a matrix-coefficient word agrees with splitting the corresponding
tensor power of the algebra itself. -/
theorem coefficientWord_snoc (n : ℕ) (w : Word D n) (x : D) :
    coefficientWord h (n+1) (snoc n w x) ≫ (splitLast A n).hom =
      (splitWord T V n w x).hom ≫ (coefficientWord h n w ⊗ₘ h.coefficient x) := by
  induction n with
  | zero =>
    change (h.coefficient x ⊗ₘ 𝟙 _) ≫ (ρ_ A.X).hom ≫ (λ_ A.X).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (𝟙 _ ⊗ₘ h.coefficient x)
    monoidal
  | succ n ih =>
    rw [splitLast_succ]
    change (h.coefficient w.1 ⊗ₘ coefficientWord h (n+1) (snoc n w.2 x)) ≫
      A.X ◁ (splitLast A n).hom ≫ _ =
      ((_ ◁ (splitWord T V n w.2 x).hom) ≫ (α_ _ _ _).inv) ≫ _
    rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, ih]
    change (h.coefficient w.1 ⊗ₘ ((splitWord T V n w.2 x).hom ≫ (coefficientWord h n w.2 ⊗ₘ h.coefficient x))) ≫
        (α_ A.X (power A n) A.X).inv =
      (_ ◁ (splitWord T V n w.2 x).hom ≫ (α_ _ _ _).inv) ≫ ((h.coefficient w.1 ⊗ₘ coefficientWord h n w.2) ⊗ₘ h.coefficient x)
    rw [Category.assoc, ← associator_inv_naturality, ← Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]

end Words
end CatLib.InternalHochschild
