/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:00:03 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RepresentationFunctor

/-! # The tensor structure on the canonical representation functor of a grading -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits EquivariantObject.RegularRep
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section
variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem cross_left (X : Center C) {Y W : Center C} (U : C) (f f' : Y.1 ⟶ W.1)
    (h : f ▷ U ≫ (W.2.β U).hom = (Y.2.β U).hom ≫ U ◁ f') :
    (X.1 ◁ f) ▷ U ≫ ((X ⊗ W).2.β U).hom = ((X ⊗ Y).2.β U).hom ≫ U ◁ X.1 ◁ f' := by
  change _ ≫ ((Center.tensorObj X W).2.β U).hom = ((Center.tensorObj X Y).2.β U).hom ≫ _
  dsimp only [Center.tensorObj_fst, Center.tensorObj_snd_β, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ (f ▷ U ≫ (W.2.β U).hom) ⊗≫ (X.2.β U).hom ▷ W.1 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ (Y.2.β U).hom ⊗≫ ((X.1 ⊗ U) ◁ f' ≫ (X.2.β U).hom ▷ W.1) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

@[reassoc] private theorem cross_right {X Z : Center C} (Y : Center C) (U : C) (f f' : X.1 ⟶ Z.1)
    (h : f ▷ U ≫ (Z.2.β U).hom = (X.2.β U).hom ≫ U ◁ f') :
    f ▷ Y.1 ▷ U ≫ ((Z ⊗ Y).2.β U).hom = ((X ⊗ Y).2.β U).hom ≫ U ◁ (f' ▷ Y.1) := by
  change _ ≫ ((Center.tensorObj Z Y).2.β U).hom = ((Center.tensorObj X Y).2.β U).hom ≫ _
  dsimp only [Center.tensorObj_fst, Center.tensorObj_snd_β, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ (Y.1 ⊗ U) ≫ Z.1 ◁ (Y.2.β U).hom) ⊗≫ (Z.2.β U).hom ▷ Y.1 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ (Y.2.β U).hom ⊗≫ (f ▷ U ≫ (Z.2.β U).hom) ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

/-- Two compatible partial crossings give a compatible crossing on tensor products. -/
theorem cross_product {X Y Z W : Center C} (U : C) (f f' : X.1 ⟶ Z.1)
    (g g' : Y.1 ⟶ W.1) (hf : f ▷ U ≫ (Z.2.β U).hom = (X.2.β U).hom ≫ U ◁ f')
    (hg : g ▷ U ≫ (W.2.β U).hom = (Y.2.β U).hom ≫ U ◁ g') :
    (f ⊗ₘ g) ▷ U ≫ ((Z ⊗ W).2.β U).hom = ((X ⊗ Y).2.β U).hom ≫ U ◁ (f' ⊗ₘ g') := by
  rw [tensorHom_def, comp_whiskerRight_assoc, cross_left Z U g g' hg, cross_right_assoc Y U f f' hf,
    ← whiskerLeft_comp, ← tensorHom_def]

end

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "I" => (𝟙_ (Center C))
local notation "U" => (𝟙_ C)
local notation "T" => (𝟙_ (FDRep k G))
local notation "P" V => FiniteCopower.obj k V (𝟙_ C)
local notation "ι" V => FiniteCopower.ι k V (𝟙_ C)
local notation "centralOf" V:max => γ.representationObject V

/-- Crossing a simple object acts on a column by its inverse degree. -/
@[reassoc] theorem representationColumn_simple (V : FDRep k G) (v : V) (i : SimpleClass C) :
    (ι V) v ▷ i.rep ≫ ((centralOf V).2.β i.rep).hom =
      ((I).2.β i.rep).hom ≫ i.rep ◁ (ι V) (V.ρ (γ.degree i)⁻¹ v) := by
  change _ ≫ (γ.representationExchange V).hom.app i.rep = (_ ≫ _) ≫ _
  rw [representationExchange_rep, column_degreeCrossing, Category.assoc]
  rfl

/-- Unit comparison of the central representation functor, given by the column of one. -/
def representationUnitIso : (I) ≅ centralOf (T) := by
  let f : (I) ⟶ centralOf (T) := homOfSimpleComm (k := k) (unitBase k C).hom fun i =>
    representationColumn_simple γ (T) (1 : k) i
  letI : IsIso f.f := (unitBase k C).isIso_hom
  exact Center.isoMk f

/-- Tensor comparison of the central representation functor: the two columns
of `v,w` map to the column of `v ⊗ w`. -/
def representationTensorIso (V W : FDRep k G) : centralOf V ⊗ centralOf W ≅ centralOf (V ⊗ W) := by
  let f : centralOf V ⊗ centralOf W ⟶ centralOf (V ⊗ W) := homOfSimpleComm (k := k) (tensorBase C V W).hom fun i => by
    apply FiniteCopower.map_tensor_ext k V W U U (tensorRight i.rep)
    intro v w
    have hp := cross_product (X := I) (Y := I) (Z := centralOf V) (W := centralOf W) i.rep
      ((ι V) v) _ ((ι W) w) _ (representationColumn_simple γ V v i) (representationColumn_simple γ W w i)
    have ht : (λ_ U).hom ▷ i.rep ≫ ((I).2.β i.rep).hom =
        (((I) ⊗ (I)).2.β i.rep).hom ≫ i.rep ◁ (λ_ U).hom := ((λ_ (I)).hom).comm i.rep
    change ((ι V) v ⊗ₘ (ι W) w) ▷ i.rep ≫ (tensorBase C V W).hom ▷ i.rep ≫ _ =
      ((ι V) v ⊗ₘ (ι W) w) ▷ i.rep ≫ ((centralOf V ⊗ centralOf W).2.β i.rep).hom ≫ _
    rw [← comp_whiskerRight_assoc, ι_pure, comp_whiskerRight_assoc,
      representationColumn_simple, ← Category.assoc, ht, Category.assoc, ← whiskerLeft_comp,
      ← Category.assoc (((ι V) v ⊗ₘ (ι W) w) ▷ i.rep), hp, Category.assoc, ← whiskerLeft_comp, ι_pure]
    rfl
  letI : IsIso f.f := (tensorBase C V W).isIso_hom
  exact Center.isoMk f

attribute [local instance] CategoricalGroupAction.trivial MonoidalGroupAction.trivial TensorGroupAction.trivial
local instance (g : G) : (CategoricalGroupAction.act C g).Additive := inferInstanceAs (𝟭 C).Additive
local instance (g : G) : (CategoricalGroupAction.act C g).Linear k := inferInstanceAs ((𝟭 C).Linear k)

/-- The canonical functor from the grading group representations is strong monoidal. -/
instance representationMonoidal : γ.representationFunctor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := γ.representationUnitIso
  μIso := γ.representationTensorIso
  μIso_hom_natural_left := fun {V W} f Z => by
    apply Center.ext
    have h := congrArg (fun t => t.f.hom) (naturalLeft k G C f Z)
    change (onMap C f ⊗ₘ 𝟙 (P Z)) ≫ _ = _ at h
    rw [tensorHom_id] at h
    exact h
  μIso_hom_natural_right := fun {V W} Z f => by
    apply Center.ext
    have h := congrArg (fun t => t.f.hom) (naturalRight k G C Z f)
    change (𝟙 (P Z) ⊗ₘ onMap C f) ≫ _ = _ at h
    rw [id_tensorHom] at h
    exact h
  associativity := fun V W Z => by
    apply Center.ext
    have h := congrArg (fun t => t.f.hom) (associative k G C V W Z)
    change ((tensorBase C V W).hom ⊗ₘ 𝟙 (P Z)) ≫ _ ≫ _ = _ ≫ (𝟙 (P V) ⊗ₘ (tensorBase C W Z).hom) ≫ _ at h
    rw [id_tensorHom, tensorHom_id] at h
    exact h
  left_unitality := fun V => by
    apply Center.ext
    have h := congrArg (fun t => t.f.hom) (leftUnit k G C V)
    change (λ_ (P V)).hom = ((ι (T)) (1 : k) ⊗ₘ 𝟙 (P V)) ≫ _ ≫ _ at h
    rw [tensorHom_id] at h
    exact h
  right_unitality := fun V => by
    apply Center.ext
    have h := congrArg (fun t => t.f.hom) (rightUnit k G C V)
    change (ρ_ (P V)).hom = (𝟙 (P V) ⊗ₘ (ι (T)) (1 : k)) ≫ _ ≫ _ at h
    rw [id_tensorHom] at h
    exact h }

end CatLib.FusionGrading
