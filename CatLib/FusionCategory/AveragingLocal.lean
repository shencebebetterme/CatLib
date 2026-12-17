/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:12:30 +08:00
-/
module

public import CatLib.FusionCategory.AveragingSandwich
public import CatLib.FusionCategory.RotatedIsotypicProjector

/-! # The local identity for averaging over simple objects (EGNO 8.75) -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Module
open CatLib.FusionCenter
namespace CatLib.Semisimple
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- The term in (8.74) coming from the specified summand of Y ⊗ U. -/
def projectedPartial (Y E : C) [ExactPairing E Y] [ExactPairing Y E]
    {U V : C} (p : Y ⊗ U ⟶ Y ⊗ U) (t : (Y ⊗ U) ⊗ V ⟶ (Y ⊗ U) ⊗ V) : U ⊗ V ⟶ U ⊗ V :=
  partialTraceLeft (η_ E Y) (ε_ Y E) ((α_ Y U V).inv ≫ p ▷ V ≫ t ≫ (α_ Y U V).hom)

theorem projectedPartial_sum {Y E : C} [ExactPairing E Y] [ExactPairing Y E] {U V : C}
    {ι : Type*} [Fintype ι] (p : ι → (Y ⊗ U ⟶ Y ⊗ U)) (t : (Y ⊗ U) ⊗ V ⟶ (Y ⊗ U) ⊗ V) :
    projectedPartial Y E (∑ j, p j) t = ∑ j, projectedPartial Y E (p j) t := by
  simp [projectedPartial, partialTraceLeft, monoidalComp, sum_whiskerRight, whiskerLeft_sum,
    Preadditive.comp_sum, Preadditive.sum_comp]

theorem insertRight_sum {X D : C} [ExactPairing X D] [ExactPairing D X] {U V : C}
    {ι : Type*} [Fintype ι] (p : ι → (U ⊗ D ⟶ U ⊗ D)) (t : X ⊗ V ⟶ X ⊗ V) :
    insertRight X D (∑ j, p j) t = ∑ j, insertRight X D (p j) t := by
  simp [insertRight, monoidalComp, tensorHom_def, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

theorem insertRight_smul {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
    {X D : C} [ExactPairing X D] [ExactPairing D X] {U V : C}
    (c : k) (p : U ⊗ D ⟶ U ⊗ D) (t : X ⊗ V ⟶ X ⊗ V) :
    insertRight X D (c • p) t = c • insertRight X D p t := by
  simp [insertRight, monoidalComp, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

section
variable (k : Type*) [Field k] [IsAlgClosed k] {A : Type*} [Category* A] [FusionCategory k A]

/-- Equation (8.75), retaining both possibly different positive dimensions. The hypothesis
on the two endomorphisms is exactly naturality on the inclusions into Y ⊗ U. -/
theorem averaging_local (i : SimpleClass A) (D Y E U V : A) [a : ExactPairing i.rep D]
    [a' : ExactPairing D i.rep] [b : ExactPairing Y E] [b' : ExactPairing E Y] [Simple E]
    (t : i.rep ⊗ V ⟶ i.rep ⊗ V) (z : (Y ⊗ U) ⊗ V ⟶ (Y ⊗ U) ⊗ V)
    (nat : ∀ f : i.rep ⟶ Y ⊗ U, f ▷ V ≫ z = t ≫ f ▷ V)
    (hx : pairingTrace k a a' ≠ 0) :
    pairingTrace k b b' • projectedPartial Y E ((simpleSupportProjector k (· = i)).app (Y ⊗ U)) z =
      pairingTrace k a a' • insertRight i.rep D
        ((simpleSupportProjector k (· = SimpleClass.of E)).app (U ⊗ D)) t := by
  classical
  let v := Basis.ofVectorSpace k (i.rep ⟶ Y ⊗ U)
  let q := projectionOfBasis k i v
  let p j := rotateOut k i.rep D Y E U (q j) ≫ rotateIn k i.rep D Y E U (v j)
  have oneTerm (j) : projectedPartial Y E (q j ≫ v j) z = insertRight i.rep D (p j) t := by
    unfold projectedPartial
    rw [comp_whiskerRight, Category.assoc, reassoc_of% (nat (v j))]
    exact rotate_insert k (v j) (q j) t
  have total : projectedPartial Y E ((simpleSupportProjector k (· = i)).app (Y ⊗ U)) z =
      insertRight i.rep D (∑ j, p j) t := by
    rw [← sum_projectionOfBasis k i (Y ⊗ U) v, projectedPartial_sum, insertRight_sum]
    exact Finset.sum_congr rfl fun j _ => oneTerm j
  have part := rotated_isotypicProjector k i.rep D Y E U v q (comp_projectionOfBasis k i v) hx
  rw [total, ← part, insertRight_smul, smul_smul]
  congr 1
  field_simp

end
end CatLib.Semisimple
