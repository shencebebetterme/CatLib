/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:41:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.DualTrace
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import CatLib.TensorCategory.Laws

/-! # Quantum trace identities for maps into double duals (EGNO 4.7.3)

All maps are arbitrary. No pivotal structure or semisimplicity is required.
As in the definitions of the two traces, EGNO's left dual is Mathlib's right
dual. The tensor product first closes the inner strand. A scalar on that
strand factors out of the trace, in particular when the unit has endomorphism
algebra the ground field.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace CatLib

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- EGNO 4.7.3(1). The dual map goes from the triple dual to the dual.
The two opposite-side duals in its trace are supplied by the same pairings. -/
theorem leftQuantumTrace_eq_rightQuantumTrace_mate [RightRigidCategory C]
    {X : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    leftQuantumTrace a = @rightQuantumTrace C _ _ (((Xᘁ : C)ᘁ : C)ᘁ : C)
      (hasLeftDualRightDual (X := ((Xᘁ : C)ᘁ : C)))
      (hasLeftDualRightDual (X := (Xᘁ : C))) (rightAdjointMate a) := by
  apply End.ext
  exact (coevaluation_comp_rightAdjointMate_assoc a _).symm

/-- The mirror of EGNO 4.7.3(1). -/
theorem rightQuantumTrace_eq_leftQuantumTrace_mate [LeftRigidCategory C]
    {X : C} (a : X ⟶ (ᘁ(ᘁX) : C)) :
    rightQuantumTrace a = @leftQuantumTrace C _ _ (ᘁ(ᘁ(ᘁX)) : C)
      (hasRightDualLeftDual (X := (ᘁ(ᘁX) : C)))
      (hasRightDualLeftDual (X := (ᘁX : C))) (leftAdjointMate a) := by
  apply End.ext
  exact (coevaluation_comp_leftAdjointMate_assoc a _).symm

/-- EGNO 4.7.3(4) for the right trace. The cyclically moved arrow becomes
its double mate. The left trace uses `FusionCenter.leftQuantumTrace_cyclic`. -/
theorem rightQuantumTrace_cyclic [LeftRigidCategory C] {X Y : C}
    (f : X ⟶ Y) (a : Y ⟶ (ᘁ(ᘁX) : C)) :
    rightQuantumTrace (f ≫ a) = rightQuantumTrace (a ≫ ᘁ(ᘁf)) := by
  apply End.ext
  change η_ (ᘁX) X ≫ (ᘁX : C) ◁ (f ≫ a) ≫ ε_ (ᘁ(ᘁX)) (ᘁX) =
    η_ (ᘁY) Y ≫ (ᘁY : C) ◁ (a ≫ ᘁ(ᘁf)) ≫ ε_ (ᘁ(ᘁY)) (ᘁY)
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← coevaluation_comp_leftAdjointMate_assoc, ← whisker_exchange_assoc,
    leftAdjointMate_comp_evaluation]

section Sums
variable [Preadditive C] [MonoidalPreadditive C] {ι : Type*} [Fintype ι]

theorem leftQuantumTrace_sum [RightRigidCategory C] {X : C}
    (a : ι → (X ⟶ (doubleDual C).obj X)) :
    leftQuantumTrace (∑ j, a j) = ∑ j, leftQuantumTrace (a j) := by
  apply End.ext
  simp [leftQuantumTrace, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

theorem rightQuantumTrace_sum [LeftRigidCategory C] {X : C}
    (a : ι → (X ⟶ (ᘁ(ᘁX) : C))) :
    rightQuantumTrace (∑ j, a j) = ∑ j, rightQuantumTrace (a j) := by
  apply End.ext
  simp [rightQuantumTrace, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- EGNO 4.7.3(2). In the block sum the target inclusions are double duals
of the source inclusions, so no choice of a biproduct of duals is necessary. -/
theorem leftQuantumTrace_biproduct [RightRigidCategory C] {V : ι → C} [HasBiproduct V]
    (a : ∀ i, V i ⟶ (doubleDual C).obj (V i)) :
    leftQuantumTrace (∑ i, biproduct.π V i ≫ a i ≫ (doubleDual C).map (biproduct.ι V i)) =
      ∑ i, leftQuantumTrace (a i) := by
  rw [leftQuantumTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FusionCenter.leftQuantumTrace_cyclic, Category.assoc, ← Functor.map_comp]
  simp

/-- The right quantum trace of a finite block sum. -/
theorem rightQuantumTrace_biproduct [LeftRigidCategory C] {V : ι → C} [HasBiproduct V]
    (a : ∀ i, V i ⟶ (ᘁ(ᘁ(V i)) : C)) :
    rightQuantumTrace (∑ i, biproduct.π V i ≫ a i ≫ ᘁ(ᘁ(biproduct.ι V i))) =
      ∑ i, rightQuantumTrace (a i) := by
  rw [rightQuantumTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightQuantumTrace_cyclic, Category.assoc, ← comp_leftAdjointMate, ← comp_leftAdjointMate]
  simp [leftAdjointMate_id]

/-- The binary direct sum formula for the left quantum trace. -/
theorem leftQuantumTrace_biprod [RightRigidCategory C] {X Y : C} [HasBinaryBiproduct X Y]
    (a : X ⟶ (doubleDual C).obj X) (b : Y ⟶ (doubleDual C).obj Y) :
    leftQuantumTrace ((biprod.fst ≫ a ≫ (doubleDual C).map biprod.inl) +
      (biprod.snd ≫ b ≫ (doubleDual C).map biprod.inr)) =
      leftQuantumTrace a + leftQuantumTrace b := by
  have add {V : C} (f g : V ⟶ (doubleDual C).obj V) :
      leftQuantumTrace (f + g) = leftQuantumTrace f + leftQuantumTrace g := by
    apply End.ext
    simp [leftQuantumTrace, Preadditive.add_comp, Preadditive.comp_add]
  rw [add, FusionCenter.leftQuantumTrace_cyclic, FusionCenter.leftQuantumTrace_cyclic biprod.snd]
  simp [← Functor.map_comp]

/-- The binary direct sum formula for the right quantum trace. -/
theorem rightQuantumTrace_biprod [LeftRigidCategory C] {X Y : C} [HasBinaryBiproduct X Y]
    (a : X ⟶ (ᘁ(ᘁX) : C)) (b : Y ⟶ (ᘁ(ᘁY) : C)) :
    rightQuantumTrace ((biprod.fst ≫ a ≫ leftAdjointMate (leftAdjointMate (biprod.inl : X ⟶ X ⊞ Y))) +
      (biprod.snd ≫ b ≫ leftAdjointMate (leftAdjointMate (biprod.inr : Y ⟶ X ⊞ Y)))) =
      rightQuantumTrace a + rightQuantumTrace b := by
  have add {V : C} (f g : V ⟶ (ᘁ(ᘁV) : C)) :
      rightQuantumTrace (f + g) = rightQuantumTrace f + rightQuantumTrace g := by
    apply End.ext
    simp [rightQuantumTrace, Preadditive.add_comp, Preadditive.comp_add]
  rw [add, rightQuantumTrace_cyclic, rightQuantumTrace_cyclic biprod.snd]
  simp [← comp_leftAdjointMate, leftAdjointMate_id]

end Sums

section Tensor

/-- The comparison for double application of Mathlib's left dual. -/
def doubleLeftDualTensor [LeftRigidCategory C] (X Y : C) :
    (ᘁ(ᘁX) : C) ⊗ (ᘁ(ᘁY) : C) ≅ (ᘁ(ᘁ(X ⊗ Y)) : C) :=
  (leftDualTensorIso (ᘁY : C) (ᘁX : C)).symm ≪≫
    { hom := ᘁ((leftDualTensorIso X Y).hom)
      inv := ᘁ((leftDualTensorIso X Y).inv)
      hom_inv_id := by rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id]
      inv_hom_id := by rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id] }

/-- Compute a left trace using any two consecutive exact pairings. -/
theorem leftQuantumTrace_of_pairings [RightRigidCategory C] {X D M : C}
    (p : ExactPairing X D) (q : ExactPairing D M) (a : X ⟶ M) :
    let e := rightDualIso (HasRightDual.exact (X := X)) p
    let h := rightDualIso q (HasRightDual.exact (X := D))
    (leftQuantumTrace (a ≫ h.hom ≫ e.homᘁ)).asHom =
      p.coevaluation' ≫ a ▷ D ≫ q.evaluation' := by
  intro e h
  have cup := rightDualIso_coevaluation (HasRightDual.exact (X := X)) p
  have cap := rightDualIso_evaluation q (HasRightDual.exact (X := D))
  change η_ X (Xᘁ) ≫ X ◁ e.hom = _ at cup
  change h.hom ▷ D ≫ ε_ D (Dᘁ) = _ at cap
  change η_ X (Xᘁ) ≫ (a ≫ h.hom ≫ e.homᘁ) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) = _
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← Category.assoc, cup, cap]

/-- Compute a right trace using any two consecutive exact pairings. -/
theorem rightQuantumTrace_of_pairings [LeftRigidCategory C] {X D M : C}
    (p : ExactPairing D X) (q : ExactPairing M D) (a : X ⟶ M) :
    let e := leftDualIso (HasLeftDual.exact (Y := X)) p
    let h := leftDualIso q (HasLeftDual.exact (Y := D))
    (rightQuantumTrace (a ≫ h.hom ≫ ᘁ(e.hom))).asHom =
      p.coevaluation' ≫ D ◁ a ≫ q.evaluation' := by
  intro e h
  have cup : η_ (ᘁX) X ≫ e.hom ▷ X = p.coevaluation' := by
    have hc := @coevaluation_comp_leftAdjointMate C _ _ X X
      (@HasLeftDual.mk C _ _ X D p) (LeftRigidCategory.leftDual X) (𝟙 X)
    change η_ (ᘁX) X ≫ e.hom ▷ X = p.coevaluation' ≫ D ◁ 𝟙 X at hc
    simpa using hc
  have cap : D ◁ h.hom ≫ ε_ (ᘁD) D = q.evaluation' := by
    have he := @leftAdjointMate_comp_evaluation C _ _ D D
      (LeftRigidCategory.leftDual D) (@HasLeftDual.mk C _ _ D M q) (𝟙 D)
    change D ◁ h.hom ≫ ε_ (ᘁD) D = 𝟙 D ▷ M ≫ q.evaluation' at he
    simpa using he
  change η_ (ᘁX) X ≫ (ᘁX : C) ◁ (a ≫ h.hom ≫ ᘁ(e.hom)) ≫ ε_ (ᘁ(ᘁX)) (ᘁX) = _
  simp only [whiskerLeft_comp, Category.assoc, leftAdjointMate_comp_evaluation]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, ← Category.assoc, cup, cap]


/-- Closing a tensor product on the left inserts the trace of the second
map on the right of the first object. This works even for a nonsimple unit. -/
theorem leftQuantumTrace_tensor_nested [RightRigidCategory C] {X Y : C}
    (x : X ⟶ ((Xᘁ : C)ᘁ : C)) (y : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom) =
      leftQuantumTrace ((ρ_ X).inv ≫ X ◁ (leftQuantumTrace y).asHom ≫ (ρ_ X).hom ≫ x) := by
  apply End.ext
  refine (leftQuantumTrace_of_pairings
    (ExactPairing.tensor (X₁ := X) (Y₁ := Xᘁ) (X₂ := Y) (Y₂ := Yᘁ))
    (ExactPairing.tensor (X₁ := (Yᘁ : C)) (Y₁ := ((Yᘁ : C)ᘁ : C))
      (X₂ := (Xᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))) (x ⊗ₘ y)).trans ?_
  let D := (Xᘁ : C)
  let E := (Yᘁ : C)
  let M := (Dᘁ : C)
  let N := (Eᘁ : C)
  change (η_ X D ⊗≫ (X ◁ η_ Y E) ▷ D ⊗≫ 𝟙 ((X ⊗ Y) ⊗ E ⊗ D)) ≫
    (x ⊗ₘ y) ▷ (E ⊗ D) ≫ (𝟙 ((M ⊗ N) ⊗ E ⊗ D) ⊗≫ M ◁ (ε_ E N ▷ D) ⊗≫ ε_ D M) =
    η_ X D ≫ ((ρ_ X).inv ≫ X ◁ (η_ Y E ≫ y ▷ E ≫ ε_ E N) ≫ (ρ_ X).hom ≫ x) ▷ D ≫ ε_ D M
  calc
    _ = η_ X D ⊗≫ (X ◁ η_ Y E) ▷ D ⊗≫ (X ◁ (y ▷ E)) ▷ D ⊗≫
        (x ▷ (N ⊗ E) ≫ M ◁ ε_ E N) ▷ D ⊗≫ ε_ D M := by
      rw [tensorHom_def']
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- On the right the inner strand belongs to the first object. -/
theorem rightQuantumTrace_tensor_nested [LeftRigidCategory C] {X Y : C}
    (x : X ⟶ (ᘁ(ᘁX) : C)) (y : Y ⟶ (ᘁ(ᘁY) : C)) :
    rightQuantumTrace ((x ⊗ₘ y) ≫ (doubleLeftDualTensor X Y).hom) =
      rightQuantumTrace ((λ_ Y).inv ≫ (rightQuantumTrace x).asHom ▷ Y ≫ (λ_ Y).hom ≫ y) := by
  apply End.ext
  refine (rightQuantumTrace_of_pairings
    (ExactPairing.tensor (X₁ := (ᘁY : C)) (Y₁ := Y) (X₂ := (ᘁX : C)) (Y₂ := X))
    (ExactPairing.tensor (X₁ := (ᘁ(ᘁX) : C)) (Y₁ := (ᘁX : C))
      (X₂ := (ᘁ(ᘁY) : C)) (Y₂ := (ᘁY : C))) (x ⊗ₘ y)).trans ?_
  let D := (ᘁX : C)
  let E := (ᘁY : C)
  let M := (ᘁD : C)
  let N := (ᘁE : C)
  change (η_ E Y ⊗≫ (E ◁ η_ D X) ▷ Y ⊗≫ 𝟙 ((E ⊗ D) ⊗ X ⊗ Y)) ≫
    (E ⊗ D) ◁ (x ⊗ₘ y) ≫ (𝟙 ((E ⊗ D) ⊗ M ⊗ N) ⊗≫ E ◁ (ε_ M D ▷ N) ⊗≫ ε_ N E) =
    η_ E Y ≫ E ◁ ((λ_ Y).inv ≫ (η_ D X ≫ D ◁ x ≫ ε_ M D) ▷ Y ≫ (λ_ Y).hom ≫ y) ≫ ε_ N E
  calc
    _ = η_ E Y ⊗≫ (E ◁ η_ D X) ▷ Y ⊗≫ E ◁ ((D ◁ x) ▷ Y) ⊗≫
        E ◁ ((D ⊗ M) ◁ y ≫ ε_ M D ▷ N) ⊗≫ ε_ N E := by
      rw [tensorHom_def]
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Tensor

section Scalar
variable {k : Type*} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {X Y : C}

/-- A scalar inner trace suffices for the product formula on the left. -/
theorem leftQuantumTrace_tensor_of_scalar [RightRigidCategory C]
    (x : X ⟶ ((Xᘁ : C)ᘁ : C)) (y : Y ⟶ ((Yᘁ : C)ᘁ : C)) (r : k)
    (h : (leftQuantumTrace y).asHom = r • 𝟙 _) :
    leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom) =
      leftQuantumTrace x * leftQuantumTrace y := by
  rw [leftQuantumTrace_tensor_nested, h]
  apply End.ext
  change _ = (leftQuantumTrace y).asHom ≫ (leftQuantumTrace x).asHom
  rw [h]
  simp [leftQuantumTrace, Linear.smul_comp, Linear.comp_smul]

/-- A scalar inner trace suffices for the product formula on the right. -/
theorem rightQuantumTrace_tensor_of_scalar [LeftRigidCategory C]
    (x : X ⟶ (ᘁ(ᘁX) : C)) (y : Y ⟶ (ᘁ(ᘁY) : C)) (r : k)
    (h : (rightQuantumTrace x).asHom = r • 𝟙 _) :
    rightQuantumTrace ((x ⊗ₘ y) ≫ (doubleLeftDualTensor X Y).hom) =
      rightQuantumTrace x * rightQuantumTrace y := by
  rw [rightQuantumTrace_tensor_nested, h]
  apply End.ext
  change _ = (rightQuantumTrace y).asHom ≫ (rightQuantumTrace x).asHom
  rw [h]
  simp [rightQuantumTrace, Linear.smul_comp, Linear.comp_smul]

end Scalar

section Products
variable (k : Type*) [Field k] [Abelian C] [Linear k C]
    [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C] {X Y : C}
include k

private theorem unit_scalar (a : End (𝟙_ C)) : ∃ r : k, a.asHom = r • 𝟙 _ := by
  obtain ⟨r, hr⟩ := (IsTensorCategory.unit_scalars (k := k) (C := C)).surjective a
  exact ⟨r, by simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom hr).symm⟩

/-- EGNO 4.7.3(3) for the left quantum trace in a tensor category. -/
theorem leftQuantumTrace_tensor
    (x : X ⟶ ((Xᘁ : C)ᘁ : C)) (y : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom) =
      leftQuantumTrace x * leftQuantumTrace y := by
  obtain ⟨r, h⟩ := unit_scalar k (leftQuantumTrace y)
  exact leftQuantumTrace_tensor_of_scalar x y r h

/-- EGNO 4.7.3(3) for the right quantum trace in a tensor category. -/
theorem rightQuantumTrace_tensor
    (x : X ⟶ (ᘁ(ᘁX) : C)) (y : Y ⟶ (ᘁ(ᘁY) : C)) :
    rightQuantumTrace ((x ⊗ₘ y) ≫ (doubleLeftDualTensor X Y).hom) =
      rightQuantumTrace x * rightQuantumTrace y := by
  obtain ⟨r, h⟩ := unit_scalar k (rightQuantumTrace x)
  exact rightQuantumTrace_tensor_of_scalar x y r h

end Products

end CatLib
