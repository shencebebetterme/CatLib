/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:43:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.TensorCategory.Equivariantization.Coherence
public import CatLib.FusionCategory.Center.Linear

/-! # The induced group action on the Drinfeld center

The multiplication and unit of the lifted action are the original comparisons
on carriers. The action preserves the canonical braiding of the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.CenterAction
open CategoryTheory MonoidalCategory MonoidalLeftAction CategoricalGroupAction FusionCenter
open scoped MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] {C : Type*} [Category* C] [MonoidalCategory C]
  [CategoricalGroupAction G C] [MonoidalGroupAction G C]

/-- The action of a morphism in the discrete group. -/
def actLeft {a b : Discrete G} (f : a ⟶ b) (Z : Center C) :
    (mapEquivalence (act C a.as)).obj Z ⟶ (mapEquivalence (act C b.as)).obj Z where
  f := f ⊵ₗ Z.1
  comm := by
    obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 _), id_actionHomLeft]
    intro X
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The multiplication comparison on central objects. -/
def assoc (a b : Discrete G) (Z : Center C) :
    (mapEquivalence (act C (a.as*b.as))).obj Z ≅
      (mapEquivalence (act C a.as)).obj ((mapEquivalence (act C b.as)).obj Z) := by
  let e := ((mapEquivalenceComp (act C b.as) (act C a.as)) ≪≫
    mapEquivalenceIso (mulIso C a.as b.as)).symm.app Z
  refine { hom := ⟨(αₗ a b Z.1).hom, ?_⟩, inv := ⟨(αₗ a b Z.1).inv, ?_⟩,
           hom_inv_id := Center.ext _ _ (Iso.hom_inv_id _),
           inv_hom_id := Center.ext _ _ (Iso.inv_hom_id _) }
  · have eq : e.hom.f = (αₗ a b Z.1).hom := by
      change inv ((mulIso C a.as b.as).hom.app Z.1) ≫ inv (𝟙 _) = _
      simp [mulIso]
    simpa only [eq, Functor.comp_obj, Functor.id_obj] using e.hom.comm
  · have eq : e.inv.f = (αₗ a b Z.1).inv := by
      change 𝟙 _ ≫ (mulIso C a.as b.as).hom.app Z.1 = _
      simp [mulIso]
    simpa only [eq, Functor.comp_obj, Functor.id_obj] using e.inv.comm

/-- The unit comparison on central objects. -/
def unit (Z : Center C) : (mapEquivalence (act C (1 : G))).obj Z ≅ Z := by
  let e := (mapEquivalenceIso (oneIso G C) ≪≫ mapEquivalenceId).app Z
  refine { hom := ⟨(λₗ[Discrete G] Z.1).hom, ?_⟩, inv := ⟨(λₗ[Discrete G] Z.1).inv, ?_⟩,
           hom_inv_id := Center.ext _ _ (Iso.hom_inv_id _),
           inv_hom_id := Center.ext _ _ (Iso.inv_hom_id _) }
  · have eq : e.hom.f = (λₗ[Discrete G] Z.1).hom := by
      change (oneIso G C).hom.app Z.1 ≫ 𝟙 _ = _
      simp
    simpa only [eq, Functor.comp_obj, Functor.id_obj] using e.hom.comm
  · have eq : e.inv.f = (λₗ[Discrete G] Z.1).inv := by
      change inv (𝟙 _) ≫ inv ((oneIso G C).hom.app Z.1) = _
      simp
    simpa only [eq, Functor.comp_obj, Functor.id_obj] using e.inv.comm

/-- Each group element transports a half-braiding by its tensor equivalence. -/
scoped instance centerAction : CategoricalGroupAction G (Center C) where
  actionObj a Z := (mapEquivalence (act C a.as)).obj Z
  actionHomLeft := actLeft
  actionHomRight a {_ _} f := (mapEquivalence (act C a.as)).map f
  actionHom {a b Z W} i f := ⟨i ⊙ₗₘ f.f, by
    rw [actionHom_def]
    exact ((actLeft i Z) ≫ (mapEquivalence (act C b.as)).map f).comm⟩
  actionAssocIso := assoc
  actionUnitIso := unit
  actionHom_def f g := Center.ext _ _ (actionHom_def f g.f)
  actionHomRight_id a Z := Center.ext _ _ (actionHomRight_id a Z.1)
  id_actionHomLeft a Z := Center.ext _ _ (id_actionHomLeft a Z.1)
  actionHom_comp i j f g := Center.ext _ _ (actionHom_comp i j f.f g.f)
  actionAssocIso_hom_naturality i j f := Center.ext _ _ (actionAssocIso_hom_naturality i j f.f)
  actionUnitIso_hom_naturality f := Center.ext _ _ (actionUnitIso_hom_naturality (C := Discrete G) f.f)
  whiskerLeft_actionHomLeft a {_ _} i Z := Center.ext _ _ (whiskerLeft_actionHomLeft a i Z.1)
  whiskerRight_actionHomLeft a i Z := Center.ext _ _ (whiskerRight_actionHomLeft a i Z.1)
  associator_actionHom a b c Z := Center.ext _ _ (associator_actionHom a b c Z.1)
  leftUnitor_actionHom a Z := Center.ext _ _ (leftUnitor_actionHom a Z.1)
  rightUnitor_actionHom a Z := Center.ext _ _ (rightUnitor_actionHom a Z.1)

@[simp] theorem center_μ (g : G) (Z W : Center C) :
    (μ (mapEquivalence (act C g)) Z W).f = μ (act C g) Z.1 W.1 :=
  Category.id_comp _

@[simp] theorem center_ε (g : G) :
    (ε (mapEquivalence (act C g))).f = ε (act C g) := Category.id_comp _

local instance actMonoidal (g : G) : (act (Center C) g).Monoidal :=
  inferInstanceAs (mapEquivalence (act C g)).Monoidal

/-- The lifted action has the original tensorators on carriers. -/
scoped instance centerMonoidal : MonoidalGroupAction G (Center C) where
  monoidal g := inferInstanceAs (mapEquivalence (act C g)).Monoidal
  mul_monoidal g h := {
    unit := by
      apply Center.ext
      change ((ε (mapEquivalence (act C g))).f ≫
        (act C g).map (ε (mapEquivalence (act C h))).f) ≫ (mulIso C g h).hom.app _ =
        (ε (mapEquivalence (act C (g*h)))).f
      simp only [center_ε]
      exact NatTrans.IsMonoidal.unit (τ := (mulIso C g h).hom)
    tensor := fun Z W => by
      apply Center.ext
      change ((μ (mapEquivalence (act C g)) _ _).f ≫ (act C g).map
        (μ (mapEquivalence (act C h)) Z W).f) ≫ (mulIso C g h).hom.app _ =
        ((mulIso C g h).hom.app Z.1 ⊗ₘ (mulIso C g h).hom.app W.1) ≫
          (μ (mapEquivalence (act C (g*h))) Z W).f
      simp only [center_μ]
      exact NatTrans.IsMonoidal.tensor (τ := (mulIso C g h).hom) Z.1 W.1 }
  one_monoidal := {
    unit := by
      apply Center.ext
      change (ε (mapEquivalence (act C (1 : G)))).f ≫ (oneIso G C).hom.app _ = 𝟙 _
      simp only [center_ε]
      exact NatTrans.IsMonoidal.unit (τ := (oneIso G C).hom)
    tensor := fun Z W => by
      apply Center.ext
      change (μ (mapEquivalence (act C (1 : G))) Z W).f ≫ (oneIso G C).hom.app _ =
        ((oneIso G C).hom.app Z.1 ⊗ₘ (oneIso G C).hom.app W.1) ≫ 𝟙 _
      simp only [center_μ]
      exact NatTrans.IsMonoidal.tensor (τ := (oneIso G C).hom) Z.1 W.1 }

/-- The center action preserves the canonical braiding. -/
scoped instance centerBraided : IsBraidedGroupAction G (Center C) where
  braided g := Functor.LaxBraided.braided (F := mapEquivalence (act C g))

end CatLib.EquivariantObject.CenterAction

namespace CatLib.EquivariantObject.CenterAction
open CategoryTheory CategoricalGroupAction FusionCenter
variable (k : Type*) [Field k] {G C : Type*} [Group G] [Category* C]
    [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- Transport of a central morphism uses the original linear map. -/
scoped instance centerTensor : TensorGroupAction k G (Center C) where
  toMonoidalGroupAction := centerMonoidal
  linear g := ⟨fun f r => Center.ext _ _ ((act C g).map_smul r f.f)⟩

end CatLib.EquivariantObject.CenterAction
