/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:27:35 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Frame

/-! # Orthogonal frames for pairs -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Classical
namespace DaggerFrame
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerLinear C]
variable {I : Type*} {S : I → C} (A : DaggerFrame S)

open scoped TensorProduct
open LinearTensorProduct CStarCategory
variable {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [DaggerLinear D] {J : Type*} {T : J → D} (B : DaggerFrame T)

local notation "L" => LinearTensorProduct ℂ C D

def pairs (S : I → C) (T : J → D) (ij : I × J) : L := ⟨S ij.1,T ij.2⟩

def pairLabel (X : L) (a : A.index X.left × B.index X.right) : I × J :=
  (A.label X.left a.1,B.label X.right a.2)

def pairParts (X : L) : Resolution (pairs S T ∘ A.pairLabel B X) X where
  proj a := LinearTensorProduct.pure ((A.parts X.left).proj a.1) ((B.parts X.right).proj a.2)
  incl a := LinearTensorProduct.pure ((A.parts X.left).incl a.1) ((B.parts X.right).incl a.2)
  self a := by rw [pure_comp,(A.parts X.left).self,(B.parts X.right).self]; rfl
  other {a b} h := by
    rw [pure_comp]
    by_cases t : a.1 = b.1
    · rw [(B.parts X.right).other (fun e => h (Prod.ext t e))]
      exact TensorProduct.tmul_zero _ _
    · rw [(A.parts X.left).other t]
      exact TensorProduct.zero_tmul _ _
  total := by
    simp only [pure_comp,Fintype.sum_prod_type]
    rw [id_eq_pure]
    unfold LinearTensorProduct.pure
    rw [← (A.parts X.left).total,← (B.parts X.right).total,TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.tmul_sum]

def tensor : DaggerFrame (pairs S T) where
  scalar p := (TensorProduct.congr (A.scalar p.1) (B.scalar p.2)).trans (TensorProduct.lid ℂ ℂ)
  restore p f := by
    induction f using hom_induction with
    | add f g h k => rw [map_add,add_smul,h,k]
    | tmul f g =>
      change (A.scalar p.1 f * B.scalar p.2 g) •
        (𝟙 (S p.1) ⊗ₜ[ℂ] 𝟙 (T p.2)) = f ⊗ₜ[ℂ] g
      rw [mul_smul,← TensorProduct.tmul_smul,TensorProduct.smul_tmul',A.restore,B.restore]
  disjoint {i j} h f := by
    induction f using hom_induction with
    | add f g u v => rw [u,v,add_zero]
    | tmul f g =>
      by_cases t : i.1 = j.1
      · rw [B.disjoint (fun e => h (Prod.ext t e)) g]
        exact TensorProduct.tmul_zero _ _
      rw [A.disjoint t f]
      exact TensorProduct.zero_tmul _ _
  index X := A.index X.left × B.index X.right
  label := A.pairLabel B
  parts := A.pairParts B
  adjoint X a := by
    change dagger ((A.parts X.left).proj a.1) ⊗ₜ[ℂ] dagger ((B.parts X.right).proj a.2) =
      (A.parts X.left).incl a.1 ⊗ₜ[ℂ] (B.parts X.right).incl a.2
    rw [A.adjoint,B.adjoint]

end DaggerFrame
end CatLib
