/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:09:26 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.ModularObject
public import CatLib.FusionCategory.Integrals.Universal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # The two induced actions and the universal integrals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

attribute [local instance] centerRigid
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (D : C)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "B" => Sigma.fst (I.obj D)
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

def rightAction : B ⊗ A ⟶ B := ((inducedModules a).obj D).a.f

def leftAction : A ⊗ B ⟶ B :=
  ((β_ (I.obj D) (I.obj (𝟙_ C))).inv ≫ ((inducedModules a).obj D).a).f

theorem right_counit :
    rightAction a D ≫ a.counit.app D =
      (a.counit.app D ⊗ₘ a.counit.app (𝟙_ C)) ≫ (ρ_ D).hom := by
  unfold rightAction
  rw [show ((inducedModules a).obj D).a = _ from
    ModuleInternalHom.comparison_action (TensorFunctor.unitInternalHom a) D]
  exact inducedAction_counit a D

theorem left_counit :
    leftAction a D ≫ a.counit.app D =
      (a.counit.app (𝟙_ C) ⊗ₘ a.counit.app D) ≫ (λ_ D).hom := by
  unfold leftAction
  rw [show ((inducedModules a).obj D).a = _ from
    ModuleInternalHom.comparison_action (TensorFunctor.unitInternalHom a) D]
  exact inducedLeftAction_counit a D

theorem right_assoc : rightAction a D ▷ A ≫ rightAction a D =
    (α_ B A A).hom ≫ B ◁ m ≫ rightAction a D := by
  let t := ((inducedModules a).obj D).action
  have h := t.assoc
  have eq : t.act ▷ I.obj (𝟙_ C) ≫ t.act =
      (α_ (I.obj D) _ _).hom ≫ I.obj D ◁ MonObj.mul
        (X := (TensorFunctor.inducedUnitAlgebra a).X) ≫ t.act := by
    erw [h, Iso.hom_inv_id_assoc]
    rfl
  exact congrArg Center.Hom.f eq

theorem right_unit : B ◁ u₀ ≫ rightAction a D = (ρ_ B).hom :=
  congrArg Center.Hom.f ((inducedModules a).obj D).action.unit

section
local instance : BraidedCategory (Center C) := reverseBraiding (Center C)
local instance : IsCommMonObj (TensorFunctor.inducedUnitAlgebra a).X :=
  inducedUnit_commutative_reverse a

theorem left_assoc : A ◁ leftAction a D ≫ leftAction a D =
    (α_ A A B).inv ≫ m ▷ B ≫ leftAction a D := by
  apply (cancel_epi (α_ A A B).hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact congrArg Center.Hom.f ((inducedModules a).obj D).action.braidedLeftAction_assoc.symm

theorem left_unit : u₀ ▷ B ≫ leftAction a D = (λ_ B).hom :=
  congrArg Center.Hom.f ((inducedModules a).obj D).action.braidedLeftAction_unit

theorem actions_commute : leftAction a D ▷ A ≫ rightAction a D =
    (α_ A B A).hom ≫ A ◁ rightAction a D ≫ leftAction a D :=
  congrArg Center.Hom.f ((inducedModules a).obj D).action.braidedLeftAction_middle

/-- The two evaluation pairings of Section 4.3. -/
theorem pairings (l : I.obj D ⟶ 𝟙_ (Center C))
    (hl : ∀ X, Function.Bijective (fun f : X ⟶ D => I.map f ≫ l)) :
    PerfectEvaluation (rightAction a D ≫ l.f) ∧
    ∀ T, Function.Bijective (fun f : T ⟶ B => A ◁ f ≫ leftAction a D ≫ l.f) := by
  let Z := I.obj (𝟙_ C)
  let W := I.obj D
  let r : W ⊗ Z ⟶ W := ((inducedModules a).obj D).a
  obtain ⟨p,hp⟩ := (perfect_induced a r (right_counit a D) l hl).pairing
  let q := BraidedCategory.exactPairing_swap Z W
  have eq : q.evaluation' = (β_ Z W).hom ≫ r ≫ l := by
    change (β_ Z W).hom ≫ p.evaluation' = _
    rw [hp]
  constructor
  · let b := mapExactPairing (Center.forget C) Z W
    have e : b.evaluation' = rightAction a D ≫ l.f := by
      change 𝟙 _ ≫ p.evaluation'.f ≫ 𝟙 _ = _
      rw [hp, id_comp, comp_id]
      rfl
    rw [← e]
    exact perfectEvaluation b
  · let b := mapExactPairing (Center.forget C) W Z
    have e : b.evaluation' = leftAction a D ≫ l.f := by
      change 𝟙 _ ≫ q.evaluation'.f ≫ 𝟙 _ = _
      rw [eq, id_comp, comp_id, ← assoc]
      rfl
    intro T
    rw [← e]
    exact perfect_left b T

end
end

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
  {D : C} (hD : IsDistinguishedObject D)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "B" => Sigma.fst (I.obj D)
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

include k hD in
/-- Theorems 4.8 and 4.11 for right integrals, with arbitrary normalization. -/
theorem right_integrals (l : I.obj D ⟶ 𝟙_ (Center C)) (nz : l ≠ 0) {T : C} (g : T ⟶ 𝟙_ C) :
    ∃! t : T ⟶ B, RightInvariant (rightAction a D) ε₀ t ∧ t ≫ l.f = g :=
  right_universal (inducedUnit_mul_counit a) (inducedUnit_one_counit a)
    (right_assoc a D) (right_unit a D) (pairings a D l (representable k a hD l nz)).1 g

include k hD in
/-- Theorems 4.8 and 4.11 for left integrals, with arbitrary normalization. -/
theorem left_integrals (l : I.obj D ⟶ 𝟙_ (Center C)) (nz : l ≠ 0) {T : C} (g : T ⟶ 𝟙_ C) :
    ∃! t : T ⟶ B, LeftInvariant (leftAction a D) ε₀ t ∧ t ≫ l.f = g :=
  left_universal (inducedUnit_mul_counit a) (inducedUnit_one_counit a)
    (left_assoc a D) (left_unit a D) (pairings a D l (representable k a hD l nz)).2 g

end CatLib.FusionCenter.Integrals
