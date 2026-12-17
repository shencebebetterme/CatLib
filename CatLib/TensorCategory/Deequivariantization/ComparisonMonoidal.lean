/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:54:27 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.TwistAction
public import CatLib.TensorCategory.Deequivariantization.CentralFree

/-! # The equivariant free-module functor is strong monoidal

The inverse tensorator sends `(x ⊗ y) ⊗ a` to the balanced class of
`(x ⊗ 1) ⊗ (y ⊗ a)`. It is therefore equivariant for the simultaneous
action of any group of central algebra automorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction CentralMonObj
open Functor.OplaxMonoidal Functor.Monoidal
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
  (A : Mon C) (ρ : G →* End A)

/-- Insertion of the algebra unit commutes with the action on the free module. -/
@[reassoc] theorem free_unit_invariant (X : C) (g : G) :
    (rightModuleMonad A.X).η.app X ≫ (freeIso A ρ X g).hom.f =
      (rightModuleMonad A.X).η.app X := by
  change ((ρ_ X).inv ≫ X ◁ MonObj.one (X := A.X)) ≫ X ◁ actHom A ρ g =
    (ρ_ X).inv ≫ X ◁ MonObj.one (X := A.X)
  rw [Category.assoc, ← whiskerLeft_comp, IsMonHom.one_hom]

variable [CentralMonObj A.X] [IsCentralAction A ρ]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local notation "D" => (RightModules A.X)
local notation "F" => Monad.free (rightModuleMonad A.X)
local notation "K" => comparison A ρ

/-- The unitor of the free module is equivariant under algebra automorphisms. -/
theorem free_η_equivariant (g : G) :
    letI := action A ρ
    letI := monoidalAction A ρ
    (freeIso A ρ (𝟙_ C) g).hom ≫ η (F) =
      (act D g).map (η (F)) ≫ η (act D g) := by
  let := action A ρ
  let := monoidalAction A ρ
  apply Monad.Algebra.Hom.ext
  rw [free_η]
  change (𝟙_ C) ◁ actHom A ρ g ≫ (λ_ A.X).hom =
    (λ_ A.X).hom ≫ (η (act D g)).f
  rw [twist_η A ρ, leftUnitor_naturality]

/-- The inverse free tensorator intertwines `1 ⊗ ρ(g)` with the simultaneous
action on the two balanced factors. -/
theorem free_δ_equivariant (X Y : C) (g : G) :
    letI := action A ρ
    letI := monoidalAction A ρ
    (freeIso A ρ (X ⊗ Y) g).hom ≫ δ (F) X Y =
      (act D g).map (δ (F) X Y) ≫ δ (act D g) ((F).obj X) ((F).obj Y) ≫
        ((freeIso A ρ X g).hom ⊗ₘ (freeIso A ρ Y g).hom) := by
  let := action A ρ
  let := monoidalAction A ρ
  apply Monad.Algebra.Hom.ext
  change (X ⊗ Y) ◁ actHom A ρ g ≫ (δ (F) X Y).f =
    (δ (F) X Y).f ≫ (δ (act D g) ((F).obj X) ((F).obj Y)).f ≫
      ((freeIso A ρ X g).hom ⊗ₘ (freeIso A ρ Y g).hom).f
  rw [free_δ_carrier, Category.assoc, Category.assoc, quotient_twist_δ_assoc A ρ,
    tensorQuotient_natural]
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  erw [← comp_whiskerRight_assoc, free_unit_invariant, associator_naturality_right_assoc,
    whisker_exchange_assoc]
  rfl

/-- The equivariant unit comparison on `F(𝟙)`. -/
def comparisonUnit :
    letI := action A ρ
    letI := monoidalAction A ρ
    𝟙_ (EquivariantModules A ρ) ≅ (K).obj (𝟙_ C) := by
  letI := action A ρ
  letI := monoidalAction A ρ
  exact (EquivariantObject.isoMk (X := (K).obj (𝟙_ C))
    (Y := 𝟙_ (EquivariantModules A ρ)) (εIso (F)).symm (free_η_equivariant A ρ)).symm

/-- The equivariant tensor comparison `F(X) ⊗_A F(Y) ≅ F(X ⊗ Y)`. -/
def comparisonTensor (X Y : C) :
    letI := action A ρ
    letI := monoidalAction A ρ
    (K).obj X ⊗ (K).obj Y ≅ (K).obj (X ⊗ Y) := by
  letI := action A ρ
  letI := monoidalAction A ρ
  exact (EquivariantObject.isoMk (X := (K).obj (X ⊗ Y)) (Y := (K).obj X ⊗ (K).obj Y)
    (μIso (F) X Y).symm (free_δ_equivariant A ρ X Y)).symm

/-- The comparison `X ↦ (X ⊗ A, 1 ⊗ ρ(g))` is strong monoidal before any
Galois, separability or finiteness assumptions on the action. -/
@[instance_reducible] def comparisonMonoidal :
    letI := action A ρ
    letI := monoidalAction A ρ
    (K).Monoidal := by
  letI := action A ρ
  letI := monoidalAction A ρ
  letI : ((K) ⋙ EquivariantObject.forget G D).LaxMonoidal :=
    (CentralMonObj.freeMonoidal A.X).toLaxMonoidal
  letI : (K).LaxMonoidal := laxMonoidalOfComposite (K) (EquivariantObject.forget G D) (comparisonUnit A ρ).hom
    (fun X Y => (comparisonTensor A ρ X Y).hom) (Category.id_comp _) (fun _ _ => Category.id_comp _)
  letI : IsIso (Functor.LaxMonoidal.ε (K)) := (comparisonUnit A ρ).isIso_hom
  letI (X Y : C) : IsIso (Functor.LaxMonoidal.μ (K) X Y) := (comparisonTensor A ρ X Y).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal _

end CatLib.GaloisAlgebra
