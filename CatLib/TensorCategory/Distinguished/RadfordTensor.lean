/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:36:22 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordTensorForms

/-! # Tensor compatibility of the Radford comparison (EGNO (7.64))

First use the tensor pairings without comparing duality choices. The
projective pairing evaluates both sides of the hexagon by moving one
argument at a time. Naturality for changes of dual then inserts the
canonical double-dual tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
  {D : C}

namespace Pairing
variable (t : Pairing k D)
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

section
variable {P L U R V A B : C}

private theorem uncurry_left [ExactPairing U L] (g : P ⟶ U ⊗ A) (f : A ⟶ B) :
    (tensorLeftHomEquiv P U L B).symm (g ≫ U ◁ f) =
      (tensorLeftHomEquiv P U L A).symm g ≫ f := by
  apply (tensorLeftHomEquiv P U L B).injective
  rw [Equiv.apply_symm_apply, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]

private theorem uncurry_right [ExactPairing R V] (g : P ⟶ A ⊗ V) (f : A ⟶ B) :
    (tensorRightHomEquiv P R V B).symm (g ≫ f ▷ V) =
      (tensorRightHomEquiv P R V A).symm g ≫ f := by
  apply (tensorRightHomEquiv P R V B).injective
  rw [Equiv.apply_symm_apply, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]

end

section
variable (X Y L M R S U W V Z : C)
    [ExactPairing L X] [ExactPairing M Y] [ExactPairing X R] [ExactPairing Y S]
    [ExactPairing U L] [ExactPairing W M] [ExactPairing R V] [ExactPairing S Z]

set_option maxHeartbeats 500000 in
/-- The comparison for tensor pairings is the composite of the two crossings. -/
theorem crossing_tensor :
    (t.crossing (X ⊗ Y) (M ⊗ L) (S ⊗ R) (U ⊗ W) (V ⊗ Z)).hom =
      (α_ U W D).hom ≫ U ◁ (t.crossing Y M S W Z).hom ≫ (α_ U D Z).inv ≫
        (t.crossing X L R U V).hom ▷ Z ≫ (α_ D V Z).hom := by
  let P := Projective.over ((U ⊗ W) ⊗ D)
  let g : P ⟶ (U ⊗ W) ⊗ D := Projective.π _
  let x := (t.crossing X L R U V).hom
  let y := (t.crossing Y M S W Z).hom
  let b := g ≫ (α_ U W D).hom
  let c := b ≫ U ◁ y
  let d := c ≫ (α_ U D Z).inv
  have := projective_tensor_left L P
  have := projective_tensor_right P S
  apply (cancel_epi g).mp
  apply (t.rightForm (X ⊗ Y) (S ⊗ R) (V ⊗ Z) P).injective
  ext a
  rw [crossing_eq, leftForm_tensor, rightForm_tensor]
  have eq : (g ≫ (α_ U W D).hom ≫ U ◁ y ≫ (α_ U D Z).inv ≫ x ▷ Z ≫ (α_ D V Z).hom) ≫
      (α_ D V Z).inv = d ≫ x ▷ Z := by simp [d, c, b]
  rw [eq, uncurry_right, crossing_eq]
  rw [← t.forms_exchange X Y L S U Z P c a]
  dsimp only [c, y]
  rw [uncurry_left, crossing_eq]

end

section
variable {X L R U V : C}
    (p : ExactPairing L X) (q : ExactPairing U L)
    (r : ExactPairing X R) (s : ExactPairing R V)

/-- Changing the two consecutive left pairings to the chosen pairings. -/
def toLeftDouble : U ≅ (ᘁ(ᘁX : C) : C) :=
  let a := leftDualIso (HasLeftDual.exact (Y := X)) p
  leftDualIso q (HasLeftDual.exact (Y := L)) ≪≫
    { hom := ᘁ(a.hom)
      inv := ᘁ(a.inv)
      hom_inv_id := by rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id]
      inv_hom_id := by rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id] }

/-- Changing the two consecutive right pairings to the chosen pairings. -/
def toRightDouble : V ≅ (doubleDual C).obj X :=
  rightDualIso s (HasRightDual.exact (X := R)) ≪≫
    dualIso (rightDualIso (HasRightDual.exact (X := X)) r)

/-- Transport through all four choices of dual. -/
theorem crossing_change :
    letI := p
    letI := q
    letI := r
    letI := s
    (toLeftDouble p q).hom ▷ D ≫ (t.component X).hom =
      (t.crossing X L R U V).hom ≫ D ◁ (toRightDouble r s).hom := by
  let := p
  let := q
  let := r
  let := s
  let a := leftDualIso (HasLeftDual.exact (Y := X)) p
  let b := rightDualIso (HasRightDual.exact (X := X)) r
  let l := leftDualIso q (HasLeftDual.exact (Y := L))
  let m := rightDualIso s (HasRightDual.exact (X := R))
  refine t.crossing_map (𝟙 X) a.hom b.hom (l.hom ≫ ᘁ(a.hom)) (m.hom ≫ b.homᘁ) ?_ ?_ ?_ ?_
  · exact @coevaluation_comp_leftAdjointMate C _ _ X X
      (@HasLeftDual.mk C _ _ X L p) (LeftRigidCategory.leftDual X) (𝟙 X)
  · have h : L ◁ l.hom ≫ ε_ (ᘁL : C) L = ε_ U L := by
      have he := @leftAdjointMate_comp_evaluation C _ _ L L
        (LeftRigidCategory.leftDual L) (@HasLeftDual.mk C _ _ L U q) (𝟙 L)
      change L ◁ l.hom ≫ ε_ (ᘁL : C) L = 𝟙 L ▷ U ≫ ε_ U L at he
      simpa using he
    rw [whiskerLeft_comp, Category.assoc, leftAdjointMate_comp_evaluation,
      whisker_exchange_assoc, h]
  · exact @coevaluation_comp_rightAdjointMate C _ _ X X
      (@HasRightDual.mk C _ _ X R r) (RightRigidCategory.rightDual X) (𝟙 X)
  · have h : m.hom ▷ R ≫ ε_ R (Rᘁ : C) = ε_ R V :=
      rightDualIso_evaluation s (HasRightDual.exact (X := R))
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, h]

end

/-- The tensor equation for the twisted comparison on every object of a finite tensor category. -/
theorem component_tensor (X Y : C) :
    (doubleLeftDualTensor X Y).hom ▷ D ≫ (t.component (X ⊗ Y)).hom =
      (α_ _ _ _).hom ≫ (doubleLeftDual C).obj X ◁ (t.component Y).hom ≫
        (α_ _ _ _).inv ≫ (t.component X).hom ▷ (doubleDual C).obj Y ≫
        (α_ _ _ _).hom ≫ D ◁ (doubleDualTensor X Y).hom := by
  refine (t.crossing_change
    (ExactPairing.tensor (X₁ := (ᘁY : C)) (Y₁ := Y) (X₂ := (ᘁX : C)) (Y₂ := X))
    (ExactPairing.tensor (X₁ := (ᘁ(ᘁX) : C)) (Y₁ := (ᘁX : C))
      (X₂ := (ᘁ(ᘁY) : C)) (Y₂ := (ᘁY : C)))
    (ExactPairing.tensor (X₁ := X) (Y₁ := Xᘁ) (X₂ := Y) (Y₂ := Yᘁ))
    (ExactPairing.tensor (X₁ := (Yᘁ : C)) (Y₁ := ((Yᘁ : C)ᘁ : C))
      (X₂ := (Xᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C)))).trans ?_
  rw [crossing_tensor]
  simp only [Category.assoc]
  rfl

end Pairing
end CatLib.Radford
