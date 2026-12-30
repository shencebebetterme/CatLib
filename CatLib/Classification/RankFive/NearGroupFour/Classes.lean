/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:00:12 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Recognition
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.Classification.ModelClasses

/-! # Tensor class counts for the order-four near groups of multiplicity four -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open CategoryTheory FusionTable TensorCategory Galois
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable (s : Shape)

abbrev tensorRel := Realization.tensorSetoid.{1,0} ℂ (RankFive.table_laws (row s))

theorem tensor_realization (P : Realization.{1,0} ℂ (RankFive.table_laws (row s))) :
    ∃! b : Marks s, (tensorRel s).r (representative s b) P := by
  simp only [Realization.tensorSetoid_iff]
  exact exists_unique s P.labels P.table_eq

theorem tensor_classified :
    ClassifiedBy (tensorRel s) (fun P => (tensor_realization s P).choose) (fun _ => True) :=
  ClassifiedBy.ofModels (representative s) (tensor_realization s)

/-- Tensor classes, with the choice of based-ring identification forgotten. -/
def tensorClasses : Quotient (tensorRel s) ≃ Marks s :=
  (tensor_classified s).labelsEquiv

@[simp] theorem tensorClasses_representative (b : Marks s) :
    tensorClasses s (Quotient.mk _ (representative s b)) = b :=
  ((tensor_realization s (representative s b)).choose_spec.2 b ((tensorRel s).refl _)).symm

theorem tensor_card : Nat.card (Quotient (tensorRel s)) = if s = .klein then 2 else 4 :=
  (Nat.card_congr (tensorClasses s)).trans (marks_card s)

/-- Both rows at once. This quotient tests tensor equivalence even
between categories submitted under different choices of the group. -/
abbrev Family := Σ t : Shape, Realization.{1,0} ℂ (RankFive.table_laws (row t))
def familyRel : Setoid Family := tensorFamilySetoid ℂ (fun P : Family => P.2.C)
abbrev Code := Σ t : Shape, Marks t
def model (i : Code) : Family := ⟨i.1,representative i.1 i.2⟩

attribute [local instance] Abelian.hasFiniteBiproducts

theorem family_realization (P : Family) : ∃! i : Code, familyRel.r (model i) P := by
  obtain ⟨s,P⟩ := P
  obtain ⟨b,hb,ub⟩ := tensor_realization s P
  refine ⟨⟨s,b⟩,hb,?_⟩
  rintro ⟨t,c⟩ h
  have E : IsTensorEquivalent ℂ (representative t c).C P.C :=
    (tensorFamilySetoid_iff ℂ (fun Y : Family => Y.2.C) _ _).mp h
  have t_eq := shape_of_equivalent (representative t c) P E
  subst t
  exact congrArg (Sigma.mk s) (ub c h)

def familyClasses : Quotient familyRel ≃ Code :=
  (ClassifiedBy.ofModels model family_realization).labelsEquiv

def codes : Code ≃ Bool ⊕ (Bool × Bool) where
  toFun
    | ⟨.klein,b⟩ => .inl b
    | ⟨.cyclic,b⟩ => .inr b
  invFun
    | .inl b => ⟨.klein,b⟩
    | .inr b => ⟨.cyclic,b⟩
  left_inv := by rintro ⟨_|_,b⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

/-- The two rows together contain six tensor classes. -/
theorem family_card : Nat.card (Quotient familyRel) = 6 := by
  rw [Nat.card_congr (familyClasses.trans codes)]
  simp

end CatLib.NearGroupFour
