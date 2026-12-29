/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:20:01 +08:00
-/
import CatLib.FusionCategory.Witt.PointedIsingFibonacci

/-! # Categorical Fibonacci products, powers, and their Witt coordinates -/

noncomputable section
open CatLib CatLib.Witt CatLib.Witt.FibonacciProduct
open scoped goldenRatio
local notation "F" => fibonacciModel
local notation "Yℓ" => yangLeeModel

example : addOrderOf (classOf (F)) = 0 := fibonacciModel_order
example : addOrderOf (classOf (Yℓ)) = 0 := yangLeeModel_order

example (m n : ℤ) :
    m • classOf (F) + n • classOf (Yℓ) = 0 ↔ m = 0 ∧ n = 0 := by
  rw [← fibonacciCoordinates_val]
  change (fibonacciCoordinates (m,n)).val = (0 : fibonacciSubgroup ℂ).val ↔ _
  rw [← Subtype.ext_iff,EmbeddingLike.map_eq_zero_iff]
  exact (Prod.mk.injEq _ _ _ _).to_iff

example (m n : ℤ) (a : ZMod 16) (b : ZMod 2) (u : OddPointedCoordinates) :
    (pointedIsingFibonacciCoordinates ((m,n),(a,b),u)).val =
      (m • classOf (F) + n • classOf (Yℓ)) +
      (a.val • classOf Ising.model + b.val • semionDifference + (pointedOddCoordinates u).val) := by
  simp

example : classOf (Model.tensorList [F,Yℓ,(F).reverse]) = classOf (Yℓ) := by
  simp

example {X : Model ℂ} (N : Fibonacci.Numbering X.C) :
    ¬ IsCompletelyAnisotropic ℂ (Model.tensorList [X,X.reverse]).C := by
  have l : Letters [X,X.reverse] := by
    intro U u
    simp at u
    rcases u with rfl|rfl <;> exact ⟨N.rank,N.nonpointed⟩
  rw [anisotropic_iff l]
  exact fun r => r X.reverse (by simp) X (by simp) (reverse_class X)

example {X T : Model ℂ} (N : Fibonacci.Numbering X.C) (n : ℕ)
    (h : n • classOf X = classOf T) : (2 + φ) ^ n ≤ fusionGlobalFPDim (C:=T.C) ℂ :=
  fibonacci_power_minimal (X:=X) (Y:=T) N n h

example {X : Model ℂ} (N : Fibonacci.Numbering X.C) (n : ℕ) (hn : n ≠ 0) :
    IsCompletelyAnisotropic ℂ (X.tensorPower n).C ∧
      ¬ IsWeaklyGroupTheoreticalFusion ℂ (X.tensorPower n).C :=
  ⟨fibonacci_power_anisotropic (X:=X) N n, fibonacci_power_not_weak (X:=X) N hn⟩

example {X : Model ℂ} (N : Fibonacci.Numbering X.C) :
    ∃! i : Bool × Bool, classOf X = fibonacciClass i.1 i.2 :=
  fibonacci_unique_class (X:=X) N

example {L T : List (Model ℂ)} (l : Letters L) (t : Letters T) :
    classOf (Model.tensorList L) = classOf (Model.tensorList T) ↔
      ∀ x, signedMultiplicity L x = signedMultiplicity T x :=
  equal_iff l t

#print axioms CatLib.FusionCenter.equivalent_of_common_simple
#print axioms CatLib.Witt.Product.anisotropic_of_disjoint
#print axioms CatLib.Witt.anisotropic_iff_minimal_dimension
#print axioms CatLib.Witt.FibonacciProduct.anisotropic_iff
#print axioms CatLib.Witt.FibonacciProduct.coordinates
#print axioms CatLib.Witt.FibonacciProduct.equal_iff
#print axioms CatLib.Witt.fibonacci_power_minimal
#print axioms CatLib.Witt.fibonacci_zsmul_injective
#print axioms CatLib.Witt.fibonacci_power_not_weak
#print axioms CatLib.Witt.fibonacciModel_order
#print axioms CatLib.Witt.yangLeeModel_order
#print axioms CatLib.Witt.fibonacci_disjoint_yangLee
#print axioms CatLib.Witt.pointedIsingFibonacciCoordinates
#print axioms CatLib.Witt.torsion_iff_pointed_ising
