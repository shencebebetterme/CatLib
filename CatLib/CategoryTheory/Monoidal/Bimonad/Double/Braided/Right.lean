/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:03:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Left
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Mirror

/-! # The coend Hopf algebra acting from the right -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Centralizer Bimonad
variable {T : Monad C} [BraidedCategory C]
variable [IsBimonad T] [RightRigidCategory C] (P : Centralizer T.toFunctor)
local notation "H" => Universal.obj (P (𝟙_ C))
open scoped MonObj ComonObj HopfObj

def mirror : Augmented C := @augmented C _ _ T (reverseBraiding C) _ _ P

theorem mirror_regular : Augmented.regular C (mirror P) :=
  @regular C _ _ T (reverseBraiding C) _ _ P

theorem mirror_crossing : (mirror P).Mirror :=
  (@Augmentation.compatible_iff C _ _ (reverseBraiding C) _ _ (mirror P).a).mp
    (@compatible C _ _ T (reverseBraiding C) _ _ P)

def rightRealization : Augmented C :=
  (mirror P).rightRealization (mirror_regular P) (mirror_crossing P)

def rightRepresentation : Comparison P.oplaxMonad (rightRealization P).T :=
  (mirror P).rightComparison (mirror_regular P) (mirror_crossing P)

theorem right_formula (X Y : C) :
    (P X).part.app Y ≫ T.obj Y ◁ (rightRepresentation P).i.hom.app X =
      X ◁ (atUnit P).part.app Y ≫ (α_ X (T.obj Y) H).inv ≫
        (β_ X (T.obj Y)).hom ▷ H ≫ (α_ _ _ _).hom :=
  @aug_v C _ _ T (reverseBraiding C) _ _ P X Y

def reversedAlgebra : @CentralBialg C _ (tensorReversal C) :=
  (mirror P).onRight (mirror_regular P) (mirror_crossing P)

theorem right_standard : RightAlgebra.Standard (reversedAlgebra P) :=
  (mirror P).onRight_standard (mirror_regular P) (mirror_crossing P)

@[instance_reducible]
def coendBialgebra : BimonObj H := RightAlgebra.bimon (reversedAlgebra P) (right_standard P)

theorem opposite_product :
    (coendBialgebra P).toMonObj.mul = (β_ H H).hom ≫
      μ[(@algebra C _ _ T (reverseBraiding C) _ _ P).X] :=
  (mirror P).onRight_mul (mirror_regular P) (mirror_crossing P)

theorem right_functor : (rightRealization P).T.toFunctor = tensorRight H := rfl

theorem right_unit (X : C) :
    (rightRealization P).T.η.app X = (ρ_ X).inv ≫ X ◁ (coendBialgebra P).toMonObj.one := rfl

theorem right_mul (X : C) :
    (rightRealization P).T.μ.app X = (α_ X H H).hom ≫ X ◁ (coendBialgebra P).toMonObj.mul := rfl

theorem right_delta (X Y : C) :
    Functor.OplaxMonoidal.δ (rightRealization P).T.toFunctor X Y =
      (X ⊗ Y) ◁ (coendBialgebra P).toComonObj.comul ≫ tensorμ X Y H H := by
  have t := (mirror P).right_delta (mirror_regular P) (mirror_crossing P) X Y
  erw [← (mirror P).onRight_comul (mirror_regular P) (mirror_crossing P)] at t
  exact t

variable [LeftRigidCategory C]

theorem coend_hopf (l : LeftFusionInvertible T) (r : RightFusionInvertible T) :
    ∃ k : HopfObj H, IsIso 𝒮[H] ∧ k.toBimonObj = coendBialgebra P :=
  RightAlgebra.hopf (reversedAlgebra P) (right_standard P)
    ((mirror P).onRight_hopf (mirror_regular P) (mirror_crossing P)
      ((left_unary_iff _).mp ⟨P.antipodeR ((right_unary_iff T).mpr r).some⟩)
      ((right_unary_iff _).mp ⟨P.antipodeL ((left_unary_iff T).mpr l).some⟩))

omit [LeftRigidCategory C] in
theorem right_counit :
    Functor.OplaxMonoidal.η (rightRealization P).T.toFunctor =
      (𝟙_ C) ◁ (coendBialgebra P).toComonObj.counit ≫ (ρ_ (𝟙_ C)).hom := rfl

omit [LeftRigidCategory C] in
theorem same_coalgebra :
    (coendBialgebra P).toComonObj.comul = Δ[(algebra P).X] ∧
    (coendBialgebra P).toComonObj.counit = ε[(algebra P).X] :=
  ⟨(mirror P).onRight_comul (mirror_regular P) (mirror_crossing P),rfl⟩

omit [LeftRigidCategory C] in
theorem coend_counit (Y : C) :
    (atUnit P).part.app Y ≫ T.obj Y ◁ (coendBialgebra P).toComonObj.counit =
      T.η.app Y ≫ (ρ_ _).inv := by
  change ((λ_ Y).inv ≫ (P (𝟙_ C)).part.app Y) ≫ T.obj Y ◁ P.counit = _
  rw [assoc,P.counit_spec]
  dsimp only [emptyPass]
  simp

omit [LeftRigidCategory C] in
theorem coend_delta (Y : C) :
    (atUnit P).part.app Y ≫ T.obj Y ◁ (coendBialgebra P).toComonObj.comul =
      (atUnit P).part.app Y ≫ (atUnit P).part.app (T.obj Y) ▷ H ≫
        (α_ _ _ _).hom ≫ T.μ.app Y ▷ (H ⊗ H) := by
  rw [(same_coalgebra P).1]
  change ((λ_ Y).inv ≫ (P (𝟙_ C)).part.app Y) ≫ T.obj Y ◁
    (P.map (λ_ (𝟙_ C)).inv ≫ P.delta (𝟙_ C) (𝟙_ C)) = _
  rw [assoc,whiskerLeft_comp,P.natural_assoc,P.delta_spec]
  have e (A : C) : (atUnit P).part.app A = (λ_ A).inv ≫ (P (𝟙_ C)).part.app A := rfl
  rw [e,e]
  dsimp only [stack]
  monoidal

end Braided
end CatLib.HopfDouble
