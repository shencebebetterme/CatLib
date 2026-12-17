/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:11:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildCoefficientProduct
public import CatLib.TensorCategory.Module.HochschildWordEvaluation

/-! # The internal Hochschild faces on matrix-coefficient words -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction ModuleInternalHom Functor.Monoidal MonObj
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v l
local notation "Word" => DavydovYetter.Multilinear.Word

section
variable {E : Type*} [Category* E] [MonoidalCategory E] (A : Mon E)

/-- The i-th internal bar face multiplies two consecutive entries. -/
def mergeFace : (n : ℕ) → Fin (n+1) → (power A (n+2) ⟶ power A (n+1))
  | _, ⟨0,_⟩ => (α_ _ _ _).inv ≫ μ[A.X] ▷ _
  | n+1, ⟨i+1,hi⟩ => A.X ◁ mergeFace n ⟨i,by omega⟩

end
namespace Words
variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- Multiply two consecutive entries in an ordered tuple. -/
def merge : (n : ℕ) → Fin (n+1) → Word D (n+2) → Word D (n+1)
  | _, ⟨0,_⟩, w => (w.1 ⊗ w.2.1,w.2.2)
  | n+1, ⟨i+1,hi⟩, w => (w.1, merge n ⟨i,by omega⟩ w.2)

end Words
attribute [local instance] FiniteMultitensorCategory.reverseTensor
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "H" => algebraKernel k h T (unmopEquiv C) r.orbit
local notation "J" => T.tensor.obj

/-- Combine two adjacent exterior pairs. -/
def exteriorMerge (X Y : Cᴹᵒᵖ) : (J).obj (coefficientPair X) ⊗ (J).obj (coefficientPair Y) ≅
    (J).obj (coefficientPair (X ⊗ Y)) :=
  μIso (J) _ _ ≪≫ (J).mapIso (Iso.prod (coefficientDualIso X Y) (Iso.refl _))

/-- Comparison between the two exterior tensor words before and after a merge. -/
def mergeWord : (n : ℕ) → (i : Fin (n+1)) → (w : Word Cᴹᵒᵖ (n+2)) →
    Words.diagonalProduct T V (n+2) w ≅ Words.diagonalProduct T V (n+1) (Words.merge n i w)
  | 0, ⟨0,_⟩, w => (α_ _ _ _).symm ≪≫ whiskerRightIso (exteriorMerge k T w.1 w.2.1) _
  | n+1, ⟨0,_⟩, w => (α_ _ _ _).symm ≪≫ whiskerRightIso (exteriorMerge k T w.1 w.2.1) _
  | n+1, ⟨i+1,hi⟩, w => whiskerLeftIso _ (mergeWord n ⟨i,by omega⟩ w.2)

/-- Every internal face acts by replacing the two labels by their tensor product. -/
theorem coefficientWord_mergeFace (n : ℕ) (i : Fin (n+1)) (w : Word Cᴹᵒᵖ (n+2)) :
    Words.coefficientWord (H) (n+2) w ≫ mergeFace (endAlgebra h) n i =
      (mergeWord k T n i w).hom ≫ Words.coefficientWord (H) (n+1) (Words.merge n i w) := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := i
    obtain rfl : i = 0 := by omega
    change ((H).coefficient w.1 ⊗ₘ ((H).coefficient w.2.1 ⊗ₘ _)) ≫ (α_ _ _ _).inv ≫ μ[(endAlgebra h).X] ▷ _ =
      ((α_ _ _ _).inv ≫ (exteriorMerge k T w.1 w.2.1).hom ▷ _) ≫ ((H).coefficient (w.1 ⊗ w.2.1) ⊗ₘ _)
    rw [← Category.assoc,associator_inv_naturality,Category.assoc,Category.assoc]
    congr 1
    rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id,← tensorHom_id,
      tensorHom_comp_tensorHom,Category.id_comp,coefficient_mul k h T r]
    simp [exteriorMerge]
  | succ n ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero =>
      change ((H).coefficient w.1 ⊗ₘ ((H).coefficient w.2.1 ⊗ₘ _)) ≫ (α_ _ _ _).inv ≫ μ[(endAlgebra h).X] ▷ _ =
        ((α_ _ _ _).inv ≫ (exteriorMerge k T w.1 w.2.1).hom ▷ _) ≫ ((H).coefficient (w.1 ⊗ w.2.1) ⊗ₘ _)
      rw [← Category.assoc,associator_inv_naturality,Category.assoc,Category.assoc]
      congr 1
      rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id,← tensorHom_id,
        tensorHom_comp_tensorHom,Category.id_comp,coefficient_mul k h T r]
      simp [exteriorMerge]
      rfl
    | succ i =>
      change ((H).coefficient w.1 ⊗ₘ _) ≫ A ◁ mergeFace (endAlgebra h) n ⟨i,by omega⟩ =
        _ ◁ (mergeWord k T n ⟨i,by omega⟩ w.2).hom ≫ ((H).coefficient w.1 ⊗ₘ _)
      rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id,ih,
        ← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp]
      rfl

end CatLib.InternalHochschild
