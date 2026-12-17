/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:33:56 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Splitting off copies of an object from a finite biproduct -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]

/-- Separate the two summand families indexed by a disjoint union. -/
def splitSumCopies (X : C) (I J : Type) [Fintype I] [Fintype J] :
    (⨁ fun _ : I ⊕ J => X) ≅ (⨁ fun _ : I => X) ⊞ (⨁ fun _ : J => X) where
  hom := biproduct.desc (Sum.elim (fun i => biproduct.ι (fun _ : I => X) i ≫ biprod.inl)
    (fun j => biproduct.ι (fun _ : J => X) j ≫ biprod.inr))
  inv := biprod.desc (biproduct.desc fun i => biproduct.ι (fun _ : I ⊕ J => X) (Sum.inl i))
    (biproduct.desc fun j => biproduct.ι (fun _ : I ⊕ J => X) (Sum.inr j))
  hom_inv_id := by apply biproduct.hom_ext'; intro a; cases a <;> simp
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biproduct.hom_ext' <;> intro i <;> simp

/-- A sum of d copies contains i explicit unit summands whenever i ≤ d. -/
def splitFinCopies (X : C) {i d : ℕ} (hi : i ≤ d) :
    (⨁ fun _ : Fin d => X) ≅ (⨁ fun _ : Fin i => X) ⊞ (⨁ fun _ : Fin (d-i) => X) := by
  let e : Fin d ≃ Fin i ⊕ Fin (d-i) := (finCongr (by omega)).trans finSumFinEquiv.symm
  exact biproduct.whiskerEquiv (g := fun _ => X) e (fun _ => Iso.refl X) ≪≫ splitSumCopies X _ _

end CatLib
