/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:08:45 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.CategoryTheory.Abelian.DeligneMultilinear
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Detecting morphisms of the free bimodule

A transformation of left translations which intertwines right multiplication
by each Deligne factor is induced by a unique morphism. Evaluate it on the
tensor unit, then propagate that value to pure tensors. Density of exterior
objects determines the transformation everywhere.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u

section
variable {E : Type*} [Category* E] [MonoidalCategory E] {X Y : E}

/-- Recover an arrow from the component at the tensor unit. -/
def tensorLeftComponent (a : tensorLeft X ⟶ tensorLeft Y) : X ⟶ Y :=
  (ρ_ X).inv ≫ a.app (𝟙_ E) ≫ (ρ_ Y).hom

theorem tensorLeftComponent_unit (a : tensorLeft X ⟶ tensorLeft Y) :
    a.app (𝟙_ E) = tensorLeftComponent a ▷ (𝟙_ E) := by
  apply (cancel_mono (ρ_ Y).hom).mp
  rw [rightUnitor_naturality, tensorLeftComponent, Iso.hom_inv_id_assoc]

/-- Right equivariance at a single pair propagates a known component. -/
theorem tensorLeftComponent_step (a : tensorLeft X ⟶ tensorLeft Y) (f : X ⟶ Y)
    (m z : E) (h : a.app m = f ▷ m)
    (e : (α_ X m z).hom ≫ a.app (m ⊗ z) = a.app m ▷ z ≫ (α_ Y m z).hom) :
    a.app (m ⊗ z) = f ▷ (m ⊗ z) := by
  apply (cancel_epi (α_ X m z).hom).mp
  rw [e, h, associator_naturality_left]

end

attribute [local instance] fusionProductCategory

variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1))
    [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
local notation "E" => FusionProduct k C D
local notation "L" => leftFactor k C D
local notation "R" => rightFactor k C D

/-- The left and right tensor factors generate the exterior objects. -/
def factorsExteriorIso (x : C) (y : D) :
    (L).obj x ⊗ (R).obj y ≅ (ofFusion k C D).tensor.obj.obj (x,y) :=
  Functor.Monoidal.μIso (purePairs k C D) (x,𝟙_ D) (𝟙_ C,y) ≪≫
    (purePairs k C D).mapIso ((ρ_ x).prod (λ_ y)) ≪≫ (ofFusionExteriorIso k C D).symm.app (x,y)

/-- A transformation between left tensor functors on a fusion product is
right linear if it commutes with right translation by either factor.
It is then whiskering by its component at the unit. -/
theorem existsUnique_tensorLeft_of_factors {X Y : E} (a : tensorLeft X ⟶ tensorLeft Y)
    (left : ∀ (m : E) (x : C),
      (α_ X m ((L).obj x)).hom ≫ a.app (m ⊗ (L).obj x) =
        a.app m ▷ (L).obj x ≫ (α_ Y m ((L).obj x)).hom)
    (right : ∀ (m : E) (y : D),
      (α_ X m ((R).obj y)).hom ≫ a.app (m ⊗ (R).obj y) =
        a.app m ▷ (R).obj y ≫ (α_ Y m ((R).obj y)).hom) :
    ∃! f : X ⟶ Y, ∀ m, a.app m = f ▷ m := by
  let f := tensorLeftComponent a
  let b := (curriedTensor E).map f
  let (m : E) : Projective m := FusionCategory.projective k m
  have rex (x : E) : rightExactLinear k E E (tensorLeft x) :=
    ⟨(exact_of_all_projective (tensorLeft x)).2, inferInstance⟩
  have h : a = b := by
    apply (ofFusion k C D).hom_ext (rex X) (rex Y)
    rintro ⟨x,y⟩
    let t := whiskerRightIso (λ_ ((L).obj x)) ((R).obj y) ≪≫ factorsExteriorIso k C D x y
    have lx := tensorLeftComponent_step a f (𝟙_ E) ((L).obj x) (tensorLeftComponent_unit a) (left _ x)
    have ly := tensorLeftComponent_step a f _ ((R).obj y) lx (right _ y)
    apply (cancel_epi ((tensorLeft X).map t.hom)).mp
    rw [a.naturality, b.naturality, ly]
    rfl
  refine ⟨f, fun m => NatTrans.congr_app h m, fun g hg => ?_⟩
  exact (whiskerRight_id_symm g).trans (by rw [← hg]; rfl)

end CatLib.DeligneTensorProduct
