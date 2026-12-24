/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:40:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.RelativeSupported
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear
public import CatLib.TensorCategory.Equivariantization

/-!
# Restricting an action to the supported part of a relative center

For a full monoidal subcategory `D ⊆ C`, relative central objects whose
carrier lies in `D` are objects of `Z(D)`. An action preserving this support
therefore restricts to a coherent action on `Z(D)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]
local notation "D" => Center P.FullSubcategory
local notation "R" => RelativeCenter P.ι
local notation "J" => ofSubcategory P

/-- Regard a supported relative central object as central in the subcategory. -/
def inSubcategory (X : RelativeCenter P.ι) (hx : P X.1) : D :=
  ⟨⟨X.1, hx⟩, {
    β U := P.isoMk (X.2.β U)
    naturality f := P.hom_ext (X.2.naturality f)
    monoidal U V := P.hom_ext (inclusion_hexagon X U V) }⟩

variable (P) in
/-- The center of the full subcategory embeds fully faithfully. -/
def ofSubcategoryFullyFaithful : (ofSubcategory P).FullyFaithful where
  preimage f := ⟨P.homMk f.f, fun U => P.hom_ext (f.comm U)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

variable (P) in
instance : (ofSubcategory P).Faithful := (ofSubcategoryFullyFaithful P).faithful

variable (P) in
instance : (ofSubcategory P).Full := (ofSubcategoryFullyFaithful P).full

theorem ofSubcategory_obj (X : RelativeCenter P.ι) (hx : P X.1) :
    (J).obj (inSubcategory X hx) = X := rfl

variable (G : Type*) [Group G] (P) [CategoricalGroupAction G (RelativeCenter P.ι)]

/-- Preservation of the subcategory of objects supported on `P`. -/
def Stable : Prop :=
  ∀ (g : G) (X : D), P ((act R g).obj ((J).obj X)).1

namespace Stable
variable {G P} (h : Stable P G)
local notation "L" => ofSubcategoryFullyFaithful P

/-- The full embedding detects all the coherence diagrams for this action. -/
@[instance_reducible] def action : CategoricalGroupAction G D where
  actionObj g X := inSubcategory _ (h g.as X)
  actionHomLeft f X := (L).preimage (f ⊵ₗ (J).obj X)
  actionHomRight g {_ _} f := (L).preimage (g ⊴ₗ (J).map f)
  actionHom f g := (L).preimage (f ⊙ₗₘ (J).map g)
  actionAssocIso a b X := (L).preimageIso (αₗ a b ((J).obj X))
  actionUnitIso X := (L).preimageIso (λₗ ((J).obj X))
  actionHom_def f g := (J).map_injective (actionHom_def f ((J).map g))
  actionHomRight_id a X := (J).map_injective (actionHomRight_id a ((J).obj X))
  id_actionHomLeft a X := (J).map_injective (id_actionHomLeft a ((J).obj X))
  actionHom_comp f p g q := (J).map_injective (actionHom_comp f p ((J).map g) ((J).map q))
  actionAssocIso_hom_naturality f p g :=
    (J).map_injective (actionAssocIso_hom_naturality f p ((J).map g))
  actionUnitIso_hom_naturality f := (J).map_injective (actionUnitIso_hom_naturality ((J).map f))
  whiskerLeft_actionHomLeft a {_ _} f X := (J).map_injective (whiskerLeft_actionHomLeft a f ((J).obj X))
  whiskerRight_actionHomLeft a f X := (J).map_injective (whiskerRight_actionHomLeft a f ((J).obj X))
  associator_actionHom a b c X := (J).map_injective (associator_actionHom a b c ((J).obj X))
  leftUnitor_actionHom a X := (J).map_injective (leftUnitor_actionHom a ((J).obj X))
  rightUnitor_actionHom a X := (J).map_injective (rightUnitor_actionHom a ((J).obj X))

open Functor.Monoidal Functor.LaxMonoidal

section Monoidal
variable [MonoidalGroupAction G (RelativeCenter P.ι)]

/-- Tensorators are inherited on the nose. -/
@[instance_reducible] def monoidal (g : G) :
    letI := h.action
    (act D g).Monoidal := by
  letI := h.action
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := (L).preimageIso (εIso (act R g))
    μIso X Y := (L).preimageIso (μIso (act R g) ((J).obj X) ((J).obj Y))
    μIso_hom_natural_left f X := (J).map_injective (μ_natural_left (act R g) ((J).map f) ((J).obj X))
    μIso_hom_natural_right X f := (J).map_injective (μ_natural_right (act R g) ((J).obj X) ((J).map f))
    associativity X Y Z := (J).map_injective
      (associativity (act R g) ((J).obj X) ((J).obj Y) ((J).obj Z))
    left_unitality X := (J).map_injective (left_unitality (act R g) ((J).obj X))
    right_unitality X := (J).map_injective (right_unitality (act R g) ((J).obj X)) }

@[instance_reducible] def monoidalAction :
    letI := h.action
    MonoidalGroupAction G D := by
  letI := h.action
  letI := h.monoidal
  exact {
    monoidal := h.monoidal
    one_monoidal := {
      unit := (J).map_injective (NatTrans.IsMonoidal.unit (τ := (oneIso G R).hom))
      tensor X Y := by
        apply (J).map_injective
        rw [MonoidalCategory.tensorHom_def]
        have e := NatTrans.IsMonoidal.tensor
          (τ := (oneIso G R).hom) ((J).obj X) ((J).obj Y)
        rw [MonoidalCategory.tensorHom_def] at e
        exact e }
    mul_monoidal g a := {
      unit := (J).map_injective (NatTrans.IsMonoidal.unit (τ := (mulIso R g a).hom))
      tensor X Y := by
        apply (J).map_injective
        rw [MonoidalCategory.tensorHom_def]
        have e := NatTrans.IsMonoidal.tensor
          (τ := (mulIso R g a).hom) ((J).obj X) ((J).obj Y)
        rw [MonoidalCategory.tensorHom_def] at e
        exact e } }

end Monoidal

variable (k : Type*) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] [TensorGroupAction k G (RelativeCenter P.ι)]

/-- A linear tensor action restricts to a linear tensor action. -/
@[instance_reducible] def tensorAction :
    letI := h.action
    TensorGroupAction k G D := by
  letI := h.action
  exact { h.monoidalAction with
    linear g := ⟨fun f a => (J).map_injective ((act R g).map_smul a ((J).map f))⟩ }

end Stable
end CatLib.RelativeCenter
