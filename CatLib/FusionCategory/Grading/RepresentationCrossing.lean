/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:49:25 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.TensorCategory.Equivariantization.RepObject
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Crossing a unit copower with a homogeneous object (EGNO 8.23.11)

With left representations and Mathlib's crossing from the central strand
on the left to the central strand on the right, a strand of degree `g`
acts on the vector label by `ρ(g⁻¹)`. The reverse crossing acts by `ρ(g)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FiniteCopower
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    (V : FDRep k G)
local notation "P" => FiniteCopower.obj k V (𝟙_ C)
local notation "ι" => FiniteCopower.ι k V (𝟙_ C)

/-- A homogeneous strand moves through the unit copower by applying the
representation of its inverse degree to the vector parameter. -/
def degreeCrossing (g : G) (X : C) : P ⊗ X ≅ X ⊗ P :=
  FiniteCopower.mapIso k V (𝟙_ C) (tensorRight X) (λ_ X)
      (EquivariantObject.RegularRep.representationIso V g⁻¹) ≪≫
    (FiniteCopower.mapIso k V (𝟙_ C) (tensorLeft X) (ρ_ X) (LinearEquiv.refl k V)).symm

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
@[reassoc] theorem column_degreeCrossing (g : G) (X : C) (v : V) :
    ι v ▷ X ≫ (degreeCrossing V g X).hom =
      (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ ι (V.ρ g⁻¹ v) := by
  unfold degreeCrossing
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  erw [map_ι_mapIso_hom k V (𝟙_ C) (tensorRight X) (λ_ X) _ v, Category.assoc,
    Category.assoc, map_ι_mapIso_hom k V (𝟙_ C) (tensorLeft X) (ρ_ X) (LinearEquiv.refl k V) _,
    Iso.inv_hom_id_assoc]
  rfl

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
@[reassoc] theorem degreeCrossing_natural (g : G) {X Y : C} (f : X ⟶ Y) :
    P ◁ f ≫ (degreeCrossing V g Y).hom = (degreeCrossing V g X).hom ≫ f ▷ P := by
  apply FiniteCopower.hom_ext_right k V (𝟙_ C) X
  intro v
  erw [← whisker_exchange_assoc, column_degreeCrossing, column_degreeCrossing_assoc, whisker_exchange]
  monoidal

/-- The natural exchange on all objects, extended additively from the
degree action on each simple representative. -/
def representationExchange : tensorLeft P ≅ tensorRight P :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (tensorLeft P) (tensorRight P) fun i => degreeCrossing V (γ.degree i) i.rep

@[reassoc] theorem representationExchange_natural {X Y : C} (f : X ⟶ Y) :
    P ◁ f ≫ (γ.representationExchange V).hom.app Y =
      (γ.representationExchange V).hom.app X ≫ f ▷ P :=
  (γ.representationExchange V).hom.naturality f

@[simp] theorem representationExchange_rep (i : SimpleClass C) :
    (γ.representationExchange V).hom.app i.rep = (degreeCrossing V (γ.degree i) i.rep).hom :=
  Semisimple.isoOfSimpleComponents_hom_app k _ _ _ _ _ i

/-- On every object of a single degree the extension is the prescribed
crossing. This includes non-simple tensor products of homogeneous objects. -/
theorem representationExchange_homogeneous {g : G} {X : C} (hx : γ.component k C g X) :
    (γ.representationExchange V).hom.app X = (degreeCrossing V g X).hom := by
  apply Semisimple.map_ext_simple (tensorLeft P) (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  by_cases nz : f = 0
  · simp [nz]
  have eq := hx i ⟨f,nz⟩
  subst g
  change P ◁ f ≫ _ = P ◁ f ≫ _
  rw [representationExchange_natural, representationExchange_rep, degreeCrossing_natural]

end CatLib.FusionGrading
