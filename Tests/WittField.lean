/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:05:15 +08:00
-/
import CatLib.FusionCategory.Witt.PointedIsingFibonacci

/-! # Rank-two Witt classes, products and scalar comparison -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt CatLib.Witt.FibonacciProduct
open scoped goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

example (x : WittGroup k) (r : ℕ) (d : ℝ) :
    HasRepresentative (fieldComparison k x) r d ↔ HasRepresentative x r d :=
  fieldComparison_representative k x r d

example (X : Model k) :
    IsCompletelyAnisotropic k X.C ↔ IsCompletelyAnisotropic ℂ X.complexRepresentative.C :=
  fieldComparison_anisotropic (X:=X) (Y:=X.complexRepresentative)
    X.complexRepresentative_class.symm X.complexRepresentative_dim

example {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (r : Nat.card (SimpleClass C) = 2) (np : ¬ IsPointedTensorCategory (C:=C)) :
    IsMugerNondegenerate C ∧
      ∃! i : Bool × Bool, Nonempty (LinearBraidedEquivalence k C (fibonacciModelOver k i).C) :=
  ⟨nondegenerate_of_nonpointed_rankTwo k r np,unique_fibonacci_form k r np⟩

example : Nat.card {x : WittGroup k // ∃ X : Model k, X.IsFibonacciType ∧ classOf X = x} = 4 :=
  card_fibonacciClasses k

example (X Y : Model k) (h : X.IsFibonacciType) (g : Y.IsFibonacciType) :
    classOf X = classOf Y ↔ TensorCategory.IsBraidedEquivalent k X.C Y.C := h.eq_iff g

example (X : Model k) (h : X.IsFibonacciType) (n : ℕ) :
    addOrderOf (classOf X) = 0 ∧ IsCompletelyAnisotropic k (X.tensorPower n).C :=
  ⟨h.order,h.power_anisotropic n⟩

example (X Y : Model k) (h : X.IsFibonacciType) (n : ℕ) (e : n • classOf X = classOf Y) :
    (2 + φ) ^ n ≤ fusionGlobalFPDim (C:=Y.C) k := h.power_minimal (Y:=Y) n e

example {L T : List (Model k)} (l : Letters L) (t : Letters T) :
    (IsCompletelyAnisotropic k (Model.tensorList L).C ↔ Reduced L) ∧
    (classOf (Model.tensorList L) = classOf (Model.tensorList T) ↔
      ∀ x, signedMultiplicity L x = signedMultiplicity T x) :=
  ⟨anisotropic_iff l,equal_iff l t⟩

example (m n : ℤ) :
    (fibonacciCoordinatesOver k (m,n)).val =
      m • classOf (fibonacciModelOver k (false,false)) +
      n • classOf (fibonacciModelOver k (true,false)) := by simp

example (m n : ℤ) (a : ZMod 16) (b : ZMod 2) (u : OddPointedCoordinates) :
    fieldComparison k (pointedIsingFibonacciCoordinatesOver k ((m,n),(a,b),u)).val =
      (pointedIsingFibonacciCoordinates ((m,n),(a,b),u)).val := by simp

example (x : WittGroup k)
    (h : x ∈ fibonacciSubgroup k ⊔ (pointedSubgroup k ⊔ isingSubgroup k)) :
    IsOfFinAddOrder x ↔ x ∈ pointedSubgroup k ⊔ isingSubgroup k :=
  torsion_iff_pointed_ising h

#print axioms CatLib.Witt.fieldComparison_representative
#print axioms CatLib.Witt.fieldComparison_anisotropic
#print axioms CatLib.Witt.unique_fibonacci_form
#print axioms CatLib.Witt.card_fibonacciClasses
#print axioms CatLib.Witt.Model.IsFibonacciType.order
#print axioms CatLib.Witt.Model.IsFibonacciType.power_anisotropic
#print axioms CatLib.Witt.Model.IsFibonacciType.power_not_weak
#print axioms CatLib.Witt.FibonacciProduct.coordinatesOver
#print axioms CatLib.Witt.pointedIsingFibonacciCoordinatesOver

example : Nat.card (Quotient (modelEquivalence (fun X : Model k => X.IsFibonacciType))) = 4 :=
  card_fibonacci_braided k

#print axioms CatLib.Witt.card_fibonacci_braided
