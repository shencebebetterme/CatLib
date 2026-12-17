/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:40:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildWords
public import CatLib.FusionCategory.Rigidity.MultilinearCochains

/-! # Evaluating coefficient families on tuples of objects -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Opposite
open Functor.Monoidal
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe v l
local notation "Word" => DavydovYetter.Multilinear.Word
section
variable {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  {k : Type l} [Field k] [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  [MonoidalCategory E] {T : DeligneTensorProduct.{v,max (v+1) l} k C D E} {V : Dᵒᵖ ⥤ C}
namespace Words

/-- Tensor product of the diagonal exterior objects in the order of the input tuple. -/
def diagonalProduct (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) (V : Dᵒᵖ ⥤ C) :
    (n : ℕ) → Word D n → E
  | 0, _ => 𝟙_ E
  | n+1, y => T.tensor.obj.obj ((V).obj (op y.1),y.1) ⊗ diagonalProduct T V n y.2

/-- Evaluate a coefficient family on one tuple. -/
def app {B : Type*} [Category* B] (Z : B) :
    (n : ℕ) → (L : E ⥤ B) → Family Z T V n L → (y : Word D n) → L.obj (diagonalProduct T V n y) ⟶ Z
  | 0, _, b, _ => b.down
  | n+1, L, b, y => app Z n (tensorLeft _ ⋙ L) (b y.1) y.2

/-- Read a function of tuples as a family with one argument at a time. -/
def ofApp {B : Type*} [Category* B] (Z : B) :
    (n : ℕ) → (L : E ⥤ B) → ((y : Word D n) → L.obj (diagonalProduct T V n y) ⟶ Z) → Family Z T V n L
  | 0, _, b => ⟨b PUnit.unit⟩
  | n+1, L, b => fun Y => ofApp Z n (tensorLeft _ ⋙ L) (fun y => b (Y,y))

/-- Evaluation is a bijection with termwise functions of tuples. -/
def components {B : Type*} [Category* B] (Z : B) (n : ℕ) (L : E ⥤ B) :
    Family Z T V n L ≃ ((y : Word D n) → L.obj (diagonalProduct T V n y) ⟶ Z) where
  toFun := app Z n L
  invFun := ofApp Z n L
  left_inv b := by
    induction n generalizing L with
    | zero => rfl
    | succ n ih => funext Y; exact ih _ (b Y)
  right_inv b := by
    induction n generalizing L with
    | zero => funext y; cases y; rfl
    | succ n ih => funext ⟨Y,s⟩; exact congrFun (ih (tensorLeft (T.tensor.obj.obj (V.obj (op Y),Y)) ⋙ L) (fun t => b (Y,t))) s

end Words
end
end CatLib.InternalHochschild
