/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:45:38 +08:00
-/
import CatLib.TensorCategory.QuantumTraceLaws

/-! # EGNO 4.7.3 for arbitrary maps, without a pivotal structure -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

section
variable [RightRigidCategory C]

example (a : X ⟶ (doubleDual C).obj X) (c : X ⟶ X) :
    leftQuantumTrace (c ≫ a) = leftQuantumTrace (a ≫ (doubleDual C).map c) :=
  FusionCenter.leftQuantumTrace_cyclic c a

example [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproduct X Y]
    (a : X ⟶ (doubleDual C).obj X) (b : Y ⟶ (doubleDual C).obj Y) :
    leftQuantumTrace ((biprod.fst ≫ a ≫ (doubleDual C).map biprod.inl) +
      (biprod.snd ≫ b ≫ (doubleDual C).map biprod.inr)) =
      leftQuantumTrace a + leftQuantumTrace b :=
  leftQuantumTrace_biprod a b

end

section
variable [LeftRigidCategory C]

example (a : X ⟶ (ᘁ(ᘁX) : C)) (c : X ⟶ X) :
    rightQuantumTrace (c ≫ a) = rightQuantumTrace (a ≫ ᘁ(ᘁc)) :=
  rightQuantumTrace_cyclic c a

example [Preadditive C] [MonoidalPreadditive C] {ι : Type*} [Fintype ι]
    {V : ι → C} [HasBiproduct V] (a : ∀ i, V i ⟶ (ᘁ(ᘁ(V i)) : C)) :
    rightQuantumTrace (∑ i, biproduct.π V i ≫ a i ≫ ᘁ(ᘁ(biproduct.ι V i))) =
      ∑ i, rightQuantumTrace (a i) :=
  rightQuantumTrace_biproduct a

end

section
variable (k : Type*) [Field k] [Abelian C] [Linear k C] [RigidCategory C]
    [MonoidalPreadditive C] [IsTensorCategory k C]
include k

example (x : X ⟶ (doubleDual C).obj X) (y : Y ⟶ (doubleDual C).obj Y) :
    leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom) =
      leftQuantumTrace x * leftQuantumTrace y :=
  leftQuantumTrace_tensor k x y

example (x : X ⟶ (ᘁ(ᘁX) : C)) (y : Y ⟶ (ᘁ(ᘁY) : C)) :
    rightQuantumTrace ((x ⊗ₘ y) ≫ (doubleLeftDualTensor X Y).hom) =
      rightQuantumTrace x * rightQuantumTrace y :=
  rightQuantumTrace_tensor k x y

end

#print axioms leftQuantumTrace_eq_rightQuantumTrace_mate
#print axioms rightQuantumTrace_eq_leftQuantumTrace_mate
#print axioms leftQuantumTrace_biprod
#print axioms rightQuantumTrace_biprod
#print axioms leftQuantumTrace_biproduct
#print axioms rightQuantumTrace_biproduct
#print axioms leftQuantumTrace_tensor_nested
#print axioms rightQuantumTrace_tensor_nested
#print axioms leftQuantumTrace_tensor_of_scalar
#print axioms rightQuantumTrace_tensor_of_scalar
#print axioms leftQuantumTrace_tensor
#print axioms rightQuantumTrace_tensor
#print axioms FusionCenter.leftQuantumTrace_cyclic
#print axioms rightQuantumTrace_cyclic
