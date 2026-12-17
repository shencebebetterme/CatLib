/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:56:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RepresentationCenter
public import CatLib.FusionCategory.Finiteness.Transformations
public import CatLib.TensorCategory.Equivariantization.RepBraided
public import CatLib.TensorCategory.Equivariantization.RepFullyFaithful
public import CatLib.TensorCategory.Crossed.Trivial

/-! # The representation functor of a grading (EGNO 8.23.11)

A morphism between the central copowers commutes with the representation
of every degree that occurs. A faithful grading therefore recovers precisely
the intertwining maps between representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits EquivariantObject.RegularRep
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "U" => (𝟙_ C)
local notation "P" V => FiniteCopower.obj k V (𝟙_ C)
local notation "ι" V => FiniteCopower.ι k V (𝟙_ C)

/-- In a semisimple category it suffices to check centrality on simple representatives. -/
def homOfSimpleComm {Z W : Center C} (f : Z.1 ⟶ W.1)
    (h : ∀ i : SimpleClass C, f ▷ i.rep ≫ (W.2.β i.rep).hom =
      (Z.2.β i.rep).hom ≫ i.rep ◁ f) : Z ⟶ W where
  f := f
  comm X := by
    let b (T : Center C) : tensorLeft T.1 ⟶ tensorRight T.1 :=
      { app := fun Y => (T.2.β Y).hom, naturality := fun {_ _} f => T.2.naturality f }
    let l := (tensoringLeft C).map f ≫ b W
    let r := b Z ≫ (tensoringRight C).map f
    have eq : l = r := (Semisimple.componentsLinearEquiv k (split_of_isAlgClosed C k)
      (IsMultifusionCategory.semisimple (k := k)) _ _).injective (funext h)
    exact NatTrans.congr_app eq X

/-- An intertwiner acts on the vector coordinate of the central copower. -/
def representationMap {V W : FDRep k G} (f : V ⟶ W) :
    γ.representationObject V ⟶ γ.representationObject W :=
  homOfSimpleComm (k := k) (onMap C f) fun i => by
    change onMap C f ▷ i.rep ≫ (γ.representationExchange W).hom.app i.rep =
      (γ.representationExchange V).hom.app i.rep ≫ i.rep ◁ onMap C f
    simp only [representationExchange_rep]
    apply FiniteCopower.hom_ext_right k V U i.rep
    intro v
    erw [← comp_whiskerRight_assoc, ι_onMap, column_degreeCrossing, column_degreeCrossing_assoc,
      ← whiskerLeft_comp, ι_onMap]
    exact congrArg (fun w => (λ_ i.rep).hom ≫ (ρ_ i.rep).inv ≫ i.rep ◁ (ι W) w)
      (DFunLike.congr_fun (congrArg (fun a => a.hom.hom) (f.comm (γ.degree i)⁻¹)) v).symm

/-- The canonical functor from representations of the grading group to the center. -/
def representationFunctor : FDRep k G ⥤ Center C where
  obj := γ.representationObject
  map := γ.representationMap
  map_id V := by
    apply Center.ext
    apply FiniteCopower.hom_ext k
    intro v
    exact (ι_onMap C (𝟙 V) v).trans (Category.comp_id _).symm
  map_comp f g := by
    apply Center.ext
    apply FiniteCopower.hom_ext k
    intro v
    change _ ≫ onMap C (f ≫ g) = _ ≫ onMap C f ≫ onMap C g
    rw [ι_onMap, ι_onMap_assoc, ι_onMap]
    rfl

attribute [local instance] CategoricalGroupAction.trivial MonoidalGroupAction.trivial
  TensorGroupAction.trivial
local instance (g : G) : (CategoricalGroupAction.act C g).Additive := inferInstanceAs (𝟭 C).Additive
local instance (g : G) : (CategoricalGroupAction.act C g).Linear k := inferInstanceAs ((𝟭 C).Linear k)
local notation "a" => frame k G C
local notation "scalar" => IsTensorCategory.unit_scalars (k := k) (C := C)

/-- The underlying linear map between vector labels, obtained by evaluation on columns. -/
def coefficient {V W : FDRep k G} (f : (P V) ⟶ (P W)) : V →ₗ[k] W :=
  ((a).vectorEquiv scalar W).symm.toLinearMap ∘ₗ Linear.rightComp k U f ∘ₗ (ι V)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
private theorem column_coefficient {V W : FDRep k G} (f : (P V) ⟶ (P W)) (v : V) :
    (ι W) (coefficient f v) = (ι V) v ≫ f :=
  ((a).vectorEquiv scalar W).apply_symm_apply _

/-- A map of central copowers intertwines the inverse degree of each simple object. -/
theorem coefficient_comm {V W : FDRep k G} (f : γ.representationObject V ⟶ γ.representationObject W)
    (i : SimpleClass C) (v : V) :
    W.ρ (γ.degree i)⁻¹ (coefficient f.f v) = coefficient f.f (V.ρ (γ.degree i)⁻¹ v) := by
  apply ((a).ι_bijective scalar W).1
  let := faithful_tensorLeft_of_nonzero k i.rep (fun z => id_nonzero i.rep (z.eq_of_src _ _))
  apply (tensorLeft i.rep).map_injective
  apply (cancel_epi (ρ_ i.rep).inv).mp
  apply (cancel_epi (λ_ i.rep).hom).mp
  have eq := congrArg (fun m => (ι V) v ▷ i.rep ≫ m) (f.comm i.rep)
  change (ι V) v ▷ i.rep ≫ f.f ▷ i.rep ≫ (γ.representationExchange W).hom.app i.rep =
    (ι V) v ▷ i.rep ≫ (γ.representationExchange V).hom.app i.rep ≫ i.rep ◁ f.f at eq
  rw [representationExchange_rep, representationExchange_rep,
    ← comp_whiskerRight_assoc, ← column_coefficient, column_degreeCrossing,
    column_degreeCrossing_assoc, ← whiskerLeft_comp, ← column_coefficient] at eq
  exact eq

/-- The intertwiner recovered from a map between central copowers of a faithful grading. -/
def intertwiner (hf : γ.IsFaithful) {V W : FDRep k G}
    (f : γ.representationObject V ⟶ γ.representationObject W) : V ⟶ W where
    hom := InducedCategory.homMk (ModuleCat.ofHom (coefficient f.f))
    comm g := by
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      change coefficient f.f (V.ρ g v) = W.ρ g (coefficient f.f v)
      obtain ⟨i,hi⟩ := hf g⁻¹
      simpa only [hi,inv_inv] using (γ.coefficient_comm f i v).symm

/-- Faithfulness of the grading makes the central copower functor fully faithful. -/
def representationFullyFaithful (hf : γ.IsFaithful) : γ.representationFunctor.FullyFaithful where
  preimage := intertwiner γ hf
  map_preimage {V W} f := by
    apply Center.ext
    apply FiniteCopower.hom_ext k
    intro v
    exact (ι_onMap C _ v).trans (column_coefficient f.f v)
  preimage_map {V W} f := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply ((a).ι_bijective scalar W).1
    exact (column_coefficient (onMap C f) v).trans (ι_onMap C f v)

end CatLib.FusionGrading

