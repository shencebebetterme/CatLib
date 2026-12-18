/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:33:49 +08:00
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Pi

/-! # Finite image detection by tensor squares -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The diagonal pure tensor determines a vector up to sign. -/
theorem tensor_square_eq {x y : V} (e : x ⊗ₜ[k] x = y ⊗ₜ[k] y) :
    x = y ∨ x = -y := by
  by_cases h : y = 0
  · subst y
    left
    by_contra n
    obtain ⟨φ,w⟩ := Module.Projective.exists_dual_eq_one k n
    let R := (TensorProduct.rid k V).toLinearMap.comp (φ.lTensor V)
    exact n (by simpa [R,w] using congrArg R e)
  obtain ⟨φ,w⟩ := Module.Projective.exists_dual_eq_one k h
  let R := (TensorProduct.rid k V).toLinearMap.comp (φ.lTensor V)
  have a : φ x • x = y := by simpa [R,w] using congrArg R e
  have b : (φ x) ^ 2 = (1 : k) ^ 2 := by
    simpa [w,sq] using congrArg φ a
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ b with z|z
  · left; simpa [z] using a
  · right; simpa [z,neg_eq_iff_eq_neg] using a

/-- A finite family of tensor squares has only finitely many square roots. -/
theorem finite_of_tensor_square (f : I → V)
    (h : (Set.range (fun i => f i ⊗ₜ[k] f i)).Finite) : (Set.range f).Finite := by
  let s (i : I) := f i ⊗ₜ[k] f i
  let t (y : Set.range s) := f y.property.choose
  let : Finite (Set.range s) := h
  apply ((Set.finite_range t).union (Set.finite_range fun y => -t y)).subset
  rintro _ ⟨i,rfl⟩
  let y : Set.range s := ⟨s i,i,rfl⟩
  rcases tensor_square_eq (k := k) (x := f i) (y := t y) y.property.choose_spec.symm with e|e
  · exact Or.inl ⟨y,e.symm⟩
  · exact Or.inr ⟨y,e.symm⟩

theorem finite_of_tests {U W J : Type*} [Finite J] (f : I → U) (p : J → U → W)
    (joint : ∀ x y, (∀ j, p j x = p j y) → x = y)
    (fin : ∀ j, (Set.range (fun i => p j (f i))).Finite) : (Set.range f).Finite := by
  let A (j : J) := Set.range fun i => p j (f i)
  let inst (j : J) : Finite (A j) := fin j
  let g (x : Set.range f) (j : J) : A j := ⟨p j x.val, by
    obtain ⟨i,e⟩ := x.property
    exact ⟨i,congrArg (p j) e⟩⟩
  exact Finite.of_injective g fun x y e => Subtype.ext (joint x.val y.val fun j =>
    congrArg Subtype.val (congrFun e j))

end CatLib.DiagonalBraid
