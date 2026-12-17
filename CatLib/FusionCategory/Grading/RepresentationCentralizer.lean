/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:04:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RepresentationTensor
public import CatLib.Models.FiniteGroupRepresentations.FunctionInvariants
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import CatLib.FusionCategory.Center.Abelian

/-! # Detecting the neutral component with the canonical central copy of Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits EquivariantObject.RegularRep
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "U" => (𝟙_ C)
local notation "P" V => FiniteCopower.obj k V (𝟙_ C)
local notation "ι" V => FiniteCopower.ι k V (𝟙_ C)

/-- In degree one the exchange is the interchange of a copower of the unit. -/
theorem representationExchange_neutral (V : FDRep k G) {X : C} (h : γ.component k C 1 X) :
    (γ.representationExchange V).hom.app X = (FiniteCopower.unitCrossing k V X).hom := by
  rw [representationExchange_homogeneous γ V h]
  apply FiniteCopower.hom_ext_right k V U X
  intro v
  rw [column_degreeCrossing, FiniteCopower.ι_unitCrossing, inv_one, map_one]
  rfl

/-- The canonical central representation has underlying object in the neutral component. -/
theorem representationObject_neutral (V : FDRep k G) : γ.component k C 1 (γ.representationObject V).1 :=
  (γ.component k C 1).prop_of_mono (biproduct.isoProduct _).hom
    ((γ.component k C 1).prop_product (fun _ => (γ.component k C 1).prop_unit))

/-- The flip of two representations is their braiding as objects of the graded center. -/
instance representationBraided : γ.representationFunctor.Braided where
  braided V W := by
    apply Center.ext
    change (tensorBase C V W).hom ≫ onMap C (β_ V W).hom =
      (γ.representationExchange V).hom.app (P W) ≫ (tensorBase C W V).hom
    rw [γ.representationExchange_neutral V (X := P W) (γ.representationObject_neutral W)]
    apply FiniteCopower.tensor_ext k V W U U
    intro v w
    rw [ι_pure_assoc, ι_onMap, tensorHom_def', Category.assoc, FiniteCopower.ι_unitCrossing_assoc,
      leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ι_pure,
      unitors_equal, Iso.hom_inv_id_assoc]
    rfl

/-- The simple matrix coefficient of monodromy is the inverse degree action.
In particular the other half-braiding introduces no action on the column. -/
theorem column_monodromy (V : FDRep k G) (Z : Center C) (i : SimpleClass C) (a : i.rep ⟶ Z.1)
    (v : V) :
    ((ι V) v ⊗ₘ a) ≫ (doubleBraiding (γ.representationObject V) Z).hom.f =
      (ι V) (V.ρ (γ.degree i)⁻¹ v) ⊗ₘ a := by
  have invUnitor : (λ_ Z).inv.f = (λ_ Z.1).inv := by
    apply (cancel_epi (λ_ Z.1).hom).mp
    exact (congrArg Center.Hom.f (λ_ Z).hom_inv_id).trans (λ_ Z.1).hom_inv_id.symm
  have unit : (Z.2.β U).hom = (ρ_ Z.1).hom ≫ (λ_ Z.1).inv := by
    rw [← invUnitor]
    exact congrArg Center.Hom.f (braiding_tensorUnit_right Z)
  change ((ι V) v ⊗ₘ a) ≫ (γ.representationExchange V).hom.app Z.1 ≫ (Z.2.β (P V)).hom = _
  rw [tensorHom_def, Category.assoc, representationExchange_natural_assoc, representationExchange_rep,
    column_degreeCrossing_assoc, whisker_exchange_assoc, Z.2.naturality, unit, tensorHom_def']
  monoidal

/-- Centralization by a given representation is detected on the simple summands of the carrier. -/
theorem centralizes_of_trivial_degrees (V : FDRep k G) (Z : Center C)
    (h : ∀ (i : SimpleClass C) (a : i.rep ⟶ Z.1), a ≠ 0 → ∀ v, V.ρ (γ.degree i)⁻¹ v = v) :
    Centralizes (γ.representationObject V) Z := by
  apply Center.ext
  apply Semisimple.map_ext_simple (tensorLeft (P V)) (IsMultifusionCategory.semisimple (k := k) Z.1)
  intro i a
  apply FiniteCopower.hom_ext_right k V U i.rep
  intro v
  change (ι V) v ▷ i.rep ≫ (P V) ◁ a ≫ _ = (ι V) v ▷ i.rep ≫ (P V) ◁ a ≫ 𝟙 _
  rw [← tensorHom_def_assoc, Category.comp_id, ← tensorHom_def, column_monodromy]
  by_cases z : a = 0
  · simp [z]
  · rw [h i a z]

/-- Every central object with neutral carrier centralizes all grading representations. -/
theorem centralizes_of_neutral (Z : Center C) (h : γ.component k C 1 Z.1) (V : FDRep k G) :
    Centralizes (γ.representationObject V) Z :=
  γ.centralizes_of_trivial_degrees V Z fun i a ha v => by rw [h i ⟨a,ha⟩, inv_one, map_one]; rfl

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
private theorem column_tensor_injective (V : FDRep k G) {X Y : C} (a : X ⟶ Y) (nz : a ≠ 0) :
    Function.Injective (fun v : V => (ι V) v ⊗ₘ a) := by
  intro v w h
  have na : U ◁ a ≠ 0 := by
    intro z
    apply nz
    apply (cancel_epi (λ_ X).hom).mp
    rw [← leftUnitor_naturality, z, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
  let b := Module.finBasis k V
  apply b.repr.injective
  ext n
  have eq := congrArg (fun f => f ≫ (FiniteCopower.π k V U (b.coord n) ⊗ₘ 𝟙 Y)) h
  change ((ι V) v ⊗ₘ a) ≫ (FiniteCopower.π k V U (b.coord n) ⊗ₘ 𝟙 Y) =
    ((ι V) w ⊗ₘ a) ≫ (FiniteCopower.π k V U (b.coord n) ⊗ₘ 𝟙 Y) at eq
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, FiniteCopower.pair,
    FiniteCopower.pair, Category.comp_id] at eq
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, id_whiskerRight,
    Category.id_comp] at eq
  exact smul_left_injective k na eq

/-- A representation centralizes a central object precisely when every degree
occurring in its carrier acts as the identity on the representation. -/
theorem centralizes_representation_iff (V : FDRep k G) (Z : Center C) :
    Centralizes (γ.representationObject V) Z ↔
      ∀ (i : SimpleClass C) (a : i.rep ⟶ Z.1), a ≠ 0 → ∀ v, V.ρ (γ.degree i)⁻¹ v = v := by
  refine ⟨fun h i a nz v => ?_, γ.centralizes_of_trivial_degrees V Z⟩
  apply column_tensor_injective V a nz
  have eq := congrArg Center.Hom.f h
  exact (γ.column_monodromy V Z i a v).symm.trans (by rw [eq, Center.id_f]; exact Category.comp_id _)

/-- The Müger centralizer of the canonical representations is exactly the full
subcategory of central objects whose carriers lie in the neutral component.
For the forward direction the regular representation alone detects degrees. -/
theorem centralizes_all_representations_iff [Fintype G] (Z : Center C) :
    (∀ V : FDRep k G, Centralizes (γ.representationObject V) Z) ↔ γ.component k C 1 Z.1 := by
  refine ⟨?_, fun h V => γ.centralizes_of_neutral Z h V⟩
  rintro h i ⟨a,nz⟩
  let B := Pi.basisFun k G
  let V := FiniteGroupRepresentations.functions k G
  have eq := (γ.centralizes_representation_iff V Z).mp (h V) i a nz (B 1)
  change TannakaDuality.FiniteGroup.leftRegular (γ.degree i)⁻¹ (B 1) = B 1 at eq
  rw [FiniteGroupRepresentations.leftRegular_basis k G, mul_one] at eq
  exact inv_eq_one.mp (B.injective eq)

/-- The canonical central functor preserves addition of intertwiners. -/
instance representationAdditive : γ.representationFunctor.Additive where
  map_add {V W f g} := by
    apply Center.ext
    apply FiniteCopower.hom_ext k
    intro v
    change _ ≫ onMap C (f + g) = _ ≫ (onMap C f + onMap C g)
    rw [ι_onMap, Preadditive.comp_add, ι_onMap, ι_onMap]
    exact (ι W).map_add _ _

/-- The canonical central functor is linear over the original field. -/
instance representationLinear : γ.representationFunctor.Linear k where
  map_smul {V W} f r := by
    apply Center.ext
    apply FiniteCopower.hom_ext k
    intro v
    change _ ≫ onMap C (r • f) = _ ≫ (r • onMap C f)
    rw [ι_onMap, Linear.comp_smul, ι_onMap]
    exact (ι W).map_smul r _

end CatLib.FusionGrading

