/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:13:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralRestriction
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.Models.FiniteGroupRepresentations.FunctionAlgebra

/-! # The function algebra becomes augmented after restriction to the neutral center

Although evaluation at one need not intertwine the left regular action of G,
all covectors on the function representation become central morphisms on
the neutral component. This gives the algebra character used in EGNO 8.23.11.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits EquivariantObject.RegularRep FiniteGroupRepresentations
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "P" => γ.component k C 1
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "U" => (𝟙_ C)
local notation "ι" V => FiniteCopower.ι k V (𝟙_ C)

/-- The Tannakian representation functor lands in the centralizer. -/
def neutralRepresentation : FDRep k G ⥤ E :=
  γ.neutralCarriers.lift γ.representationFunctor γ.representationObject_neutral

instance : γ.neutralRepresentation.Monoidal :=
  monoidalLift γ.neutralCarriers γ.representationFunctor γ.representationObject_neutral

instance : γ.neutralRepresentation.Braided where
  braided V W := γ.neutralCarriers.hom_ext (Functor.LaxBraided.braided (F := γ.representationFunctor) V W)

local notation "H" => neutralRepresentation γ ⋙ neutralRestriction γ

/-- Every covector on V defines a central map from the restricted representation to the unit. -/
def neutralCovector (V : FDRep k G) (φ : Module.Dual k V) : (H).obj V ⟶ 𝟙_ (Center B) where
  f := (P).homMk (FiniteCopower.π k V U φ)
  comm X := by
    apply (P).hom_ext
    change FiniteCopower.π k V U φ ▷ X.obj ≫ (λ_ X.obj).hom ≫ (ρ_ X.obj).inv =
      (γ.representationExchange V).hom.app X.obj ≫ X.obj ◁ FiniteCopower.π k V U φ
    rw [γ.representationExchange_neutral V X.property]
    apply FiniteCopower.hom_ext_right k V U X.obj
    intro v
    rw [← comp_whiskerRight_assoc, FiniteCopower.pair, FiniteCopower.ι_unitCrossing_assoc,
      ← whiskerLeft_comp, FiniteCopower.pair]
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]

variable [Finite G]
local notation "A" => functionAlgebra k G
local notation "V" => functions k G

/-- Evaluation at a chosen group element is an algebra character after restriction to Z(C₁). -/
def neutralCharacter (g : G) : (H).mapMon.obj (A) ⟶ Mon.trivial (Center B) := by
  refine Mon.Hom.mk' (γ.neutralCovector (V) (LinearMap.proj g)) ?_ ?_
  · apply Center.ext
    apply (P).hom_ext
    change (((𝟙 U) ≫ (ι (𝟙_ (FDRep k G))) (1 : k)) ≫ onMap C (constant k G)) ≫
      FiniteCopower.π k (V) U _ = _
    rw [Category.id_comp, Category.assoc, ι_onMap_assoc, FiniteCopower.pair]
    exact one_smul k _
  · apply Center.ext
    apply (P).hom_ext
    apply FiniteCopower.tensor_ext k (V) (V) U U
    intro f h
    change ((ι (V)) f ⊗ₘ (ι (V)) h) ≫
      (((𝟙 _) ≫ (tensorBase C (V) (V)).hom) ≫ onMap C (pointwise k G)) ≫ FiniteCopower.π k (V) U _ = _
    rw [Category.id_comp, Category.assoc, ι_pure_assoc, ι_onMap_assoc, FiniteCopower.pair]
    change (λ_ U).hom ≫ ((f g * h g) • 𝟙 U) =
      ((ι (V)) f ⊗ₘ (ι (V)) h) ≫ (FiniteCopower.π k (V) U _ ⊗ₘ FiniteCopower.π k (V) U _) ≫ (λ_ U).hom
    rw [← Category.assoc, tensorHom_comp_tensorHom, FiniteCopower.pair, FiniteCopower.pair]
    simp [tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

end CatLib.FusionGrading

