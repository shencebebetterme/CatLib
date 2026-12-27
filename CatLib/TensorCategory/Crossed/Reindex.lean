/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:24:47 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.CrossedEquivalence
public import CatLib.TensorCategory.Module.ExtendLineator
public import Mathlib.CategoryTheory.Monoidal.Discrete

/-! # Changing the group of a crossed braiding along an isomorphism

Restriction along the induced monoidal functor of discrete categories takes
care of the action constraints. The crossed hexagons and equivariance then
involve only the equalities of group elements defining that functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false

variable {G H : Type*} [Group G] [Group H]

namespace CategoricalGroupAction
section Restrict
variable (p : H →* G) (C : Type*) [Category* C] [CategoricalGroupAction G C]

/-- Restriction along a homomorphism of groups. -/
@[instance_reducible] def restrict : CategoricalGroupAction H C :=
  RestrictAction.action (Discrete.monoidalFunctor p) C

private theorem act_eq {a b : G} (h : a = b) (X : C) :
    (Discrete.eqToHom (X := Discrete.mk a) (Y := Discrete.mk b) h ⊵ₗ X) =
      (eqToHom (congrArg (act C) h)).app X := by
  subst b
  rw [Subsingleton.elim (Discrete.eqToHom _) (𝟙 _), id_actionHomLeft]
  rfl

theorem restrict_mulIso (g h : H) :
    letI := restrict p C
    mulIso C g h = mulIso C (p g) (p h) ≪≫ eqToIso (congrArg (act C) (p.map_mul g h).symm) := by
  apply Iso.ext_inv
  ext X
  change (δ (Discrete.monoidalFunctor p) (Discrete.mk g) (Discrete.mk h) ⊵ₗ X) ≫
    (mulIso C (p g) (p h)).inv.app X = (eqToHom (congrArg (act C) (p.map_mul g h))).app X ≫
    (mulIso C (p g) (p h)).inv.app X
  rw [Discrete.monoidalFunctor_δ]
  exact congrArg (· ≫ _) (act_eq C (p.map_mul g h) X)

theorem restrict_oneIso :
    letI := restrict p C
    oneIso H C = eqToIso (congrArg (act C) p.map_one) ≪≫ oneIso G C := by
  apply Iso.ext
  ext X
  change (η (Discrete.monoidalFunctor p) ⊵ₗ X) ≫ (oneIso G C).hom.app X =
    (eqToHom (congrArg (act C) p.map_one)).app X ≫ (oneIso G C).hom.app X
  rw [Discrete.monoidalFunctor_η]
  exact congrArg (· ≫ _) (act_eq C p.map_one X)

private theorem mulIso_inv_congr {a b u : G} (h : a = b) (Y : C) :
    (mulIso C a u).inv.app Y ≫ (eqToHom (congrArg (act C) h)).app ((act C u).obj Y) =
    (eqToHom (congrArg (act C) (congrArg (· * u) h))).app Y ≫ (mulIso C b u).inv.app Y := by
  subst b
  simp

theorem restrict_conjugationIso (h g : H) (Y : C) :
    letI := restrict p C
    (conjugationIso C h g).hom.app Y =
      (conjugationIso C (p h) (p g)).hom.app Y ≫
        (eqToHom (congrArg (act C)
          (show p h * p g * (p h)⁻¹ = p (h * g * h⁻¹) by simp))).app ((act C (p h)).obj Y) := by
  simp only [conjugationIso, restrict_mulIso p C, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    eqToIso.hom, eqToIso.inv, NatTrans.comp_app, Category.assoc]
  rw [mulIso_inv_congr]
  simp only [eqToHom_app, eqToHom_trans_assoc]
  simp

variable [MonoidalCategory C]

theorem act_eq_monoidal [MonoidalGroupAction G C] {a b : G} (h : a = b) :
    (eqToHom (congrArg (act C) h)).IsMonoidal := by
  subst b
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (act C a)))

/-- The original monoidal structures on the action functors are unchanged.
The coherences for multiplication and the unit use the equalities of the
homomorphism, viewed as monoidal natural transformations. -/
@[instance_reducible] def restrictMonoidal [MonoidalGroupAction G C] :
    letI := restrict p C
    MonoidalGroupAction H C := by
  letI := restrict p C
  letI (g : H) : (act C g).Monoidal := MonoidalGroupAction.monoidal (p g)
  refine { monoidal := fun g => inferInstance, mul_monoidal := ?_, one_monoidal := ?_ }
  · intro g h
    rw [restrict_mulIso p C g h, Iso.trans_hom, eqToIso.hom]
    let := act_eq_monoidal C (p.map_mul g h).symm
    infer_instance
  · rw [restrict_oneIso p C, Iso.trans_hom, eqToIso.hom]
    let := act_eq_monoidal C p.map_one
    infer_instance

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- Restriction of a tensor action along any group homomorphism. -/
@[instance_reducible] def restrictTensor [TensorGroupAction k G C] :
    letI := restrict p C
    TensorGroupAction k H C := by
  letI := restrict p C
  exact { toMonoidalGroupAction := restrictMonoidal p C
          linear := fun g => TensorGroupAction.linear (p g) }

end Restrict

section Extend

variable {C D : Type*} [Category* C] [Category* D]
  [CategoricalGroupAction G C] [CategoricalGroupAction G D] (e : H ≃* G)
  (J : letI := restrict e.toMonoidHom C
       letI := restrict e.toMonoidHom D
       ModuleEquivalence (Discrete H) C D)

theorem discrete_isEquivalence : (Discrete.monoidalFunctor e.toMonoidHom).IsEquivalence :=
  (Discrete.equivalence e.toEquiv).isEquivalence_functor

/-- Extend a module equivalence for the restricted actions along a group isomorphism. -/
def extendEquivalence : ModuleEquivalence (Discrete G) C D := by
  letI := restrict e.toMonoidHom C
  letI := restrict e.toMonoidHom D
  let := discrete_isEquivalence e
  exact { toModuleFunctor :=
            RestrictAction.extend (Discrete.monoidalFunctor e.toMonoidHom) J.toModuleFunctor
          isEquivalence := J.isEquivalence }

theorem extendEquivalence_lineator (h : H) :
    letI := restrict e.toMonoidHom C
    letI := restrict e.toMonoidHom D
    (lineatorIso (extendEquivalence e J).toFunctor (e h)).hom = (lineatorIso J.toFunctor h).hom := by
  let := restrict e.toMonoidHom C
  let := restrict e.toMonoidHom D
  let := discrete_isEquivalence e
  ext X
  exact RestrictAction.extendMap_obj (Discrete.monoidalFunctor e.toMonoidHom)
    J.toModuleFunctor (Discrete.mk h) X

end Extend
end CategoricalGroupAction

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

/-- Relabel the homogeneous components along a group isomorphism. -/
def FusionGrading.reindex (γ : FusionGrading k C G) (e : H ≃* G) : FusionGrading k C H where
  degree i := e.symm (γ.degree i)
  mul_degree i j l m := by rw [γ.mul_degree i j l m, map_mul]

@[simp] theorem FusionGrading.reindex_component (γ : FusionGrading k C G) (e : H ≃* G)
    (h : H) (X : C) :
    (γ.reindex e).component k C h X ↔ γ.component k C (e h) X := by
  constructor
  · exact fun hx i hi => e.symm_apply_eq.mp (hx i hi)
  · exact fun hx i hi => e.symm_apply_eq.mpr (hx i hi)

namespace CrossedBraiding
variable [CategoricalGroupAction G C] [TensorGroupAction k G C]
  {γ : FusionGrading k C G} (B : CrossedBraiding γ) (e : H ≃* G)

@[reassoc] theorem cross_congr {g h : G} (p : g = h) {X : C}
    (hx : γ.component k C g X) (hy : γ.component k C h X) (Y : C) :
    (B.cross hx Y).hom ≫ (eqToHom (congrArg (act C) p)).app Y ▷ X = (B.cross hy Y).hom := by
  subst h
  simp

/-- Pull a crossed braiding back along a group isomorphism. -/
def reindex :
    letI := restrict e.toMonoidHom C
    letI := restrictTensor e.toMonoidHom C k
    CrossedBraiding (γ.reindex e) := by
  letI := restrict e.toMonoidHom C
  letI := restrictTensor e.toMonoidHom C k
  have tr (h : H) {g : H} {X : C} (hx : (γ.reindex e).component k C g X) :
      (γ.reindex e).component k C (h * g * h⁻¹) ((act C h).obj X) := by
    rw [FusionGrading.reindex_component, map_mul, map_mul, map_inv]
    exact B.translate (e h) ((γ.reindex_component e g X).mp hx)
  refine {
    translate := tr
    cross := fun {g X} hx => B.cross ((γ.reindex_component e g X).mp hx)
    naturality_left := fun {g X X'} hx hx' => B.naturality_left
      ((γ.reindex_component e g X).mp hx) ((γ.reindex_component e g X').mp hx')
    naturality_right := fun {g X _ _} hx => B.naturality_right ((γ.reindex_component e g X).mp hx)
    hexagon_forward := fun {g X} hx => B.hexagon_forward ((γ.reindex_component e g X).mp hx)
    unit_right := fun {g X} hx => B.unit_right ((γ.reindex_component e g X).mp hx)
    equivariance := ?_
    hexagon_reverse := ?_
    unit_left := ?_ }
  · intro h g X hx Y
    rw [restrict_conjugationIso e.toMonoidHom, comp_whiskerRight]
    erw [B.equivariance_assoc]
    exact B.cross_congr (by simp) _ _ _
  · intro g h X Y hx hy Z
    rw [restrict_mulIso e.toMonoidHom, Iso.trans_inv, eqToIso.inv, NatTrans.comp_app,
      comp_whiskerRight, Category.assoc]
    erw [B.cross_congr_assoc (e.map_mul g h) _ (γ.tensor_support ((γ.reindex_component e g X).mp hx)
      ((γ.reindex_component e h Y).mp hy))]
    exact B.hexagon_reverse _ _ Z
  · intro Y
    rw [restrict_oneIso e.toMonoidHom, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
      comp_whiskerRight]
    erw [B.cross_congr_assoc e.map_one _ (γ.component k C 1).prop_unit]
    exact B.unit_left Y

variable {B}
  {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
  [CategoricalGroupAction G D] [TensorGroupAction k G D]
  {τ : FusionGrading k D G} {A : CrossedBraiding τ}

/-- Crossed equivalences for the actions pulled back along `e`. -/
abbrev ReindexedEquivalence (B : CrossedBraiding γ) (A : CrossedBraiding τ) (e : H ≃* G) :=
  letI := restrict e.toMonoidHom C
  letI := restrictTensor e.toMonoidHom C k
  letI := restrict e.toMonoidHom D
  letI := restrictTensor e.toMonoidHom D k
  CrossedEquivalence (B.reindex e) (A.reindex e)

/-- An equivariant braided equivalence restricts along any group isomorphism. -/
def CrossedEquivalence.reindex (J : CrossedEquivalence B A) :
    ReindexedEquivalence B A e := by
  letI := restrict e.toMonoidHom C
  letI := restrictTensor e.toMonoidHom C k
  letI := restrict e.toMonoidHom D
  letI := restrictTensor e.toMonoidHom D k
  exact {
    equiv := {
      toModuleFunctor :=
        RestrictAction.restrict (Discrete.monoidalFunctor e.toMonoidHom) J.equiv.toModuleFunctor
      isEquivalence := J.equiv.isEquivalence }
    kLinear := J.kLinear
    additive := J.additive
    monoidal := J.monoidal
    lineator h := J.lineator (e h)
    component {X h} hx :=
      (τ.reindex_component e h _).mpr (J.component ((γ.reindex_component e h X).mp hx))
    cross {X h} hx Y := J.cross ((γ.reindex_component e h X).mp hx) Y }

/-- Recover an equivariant braided equivalence from a relabelling of both groups.
The underlying linear tensor functor is unchanged. -/
def CrossedEquivalence.ofReindex (J : ReindexedEquivalence B A e) :
    CrossedEquivalence B A := by
  letI := restrict e.toMonoidHom C
  letI := restrictTensor e.toMonoidHom C k
  letI := restrict e.toMonoidHom D
  letI := restrictTensor e.toMonoidHom D k
  exact {
    equiv := extendEquivalence e J.equiv
    kLinear := J.kLinear
    additive := J.additive
    monoidal := J.monoidal
    lineator g := by
      obtain ⟨h, rfl⟩ := e.surjective g
      rw [extendEquivalence_lineator]
      exact J.lineator h
    component {X g} hx := by
      obtain ⟨h, rfl⟩ := e.surjective g
      exact (τ.reindex_component e h _).mp (J.component ((γ.reindex_component e h X).mpr hx))
    cross {X g} hx Y := by
      obtain ⟨h, rfl⟩ := e.surjective g
      rw [extendEquivalence_lineator]
      exact J.cross ((γ.reindex_component e h X).mpr hx) Y }

theorem nonempty_crossedEquivalence_reindex_iff :
    Nonempty (ReindexedEquivalence B A e) ↔
      Nonempty (CrossedEquivalence B A) :=
  ⟨Nonempty.map (CrossedEquivalence.ofReindex e), Nonempty.map (CrossedEquivalence.reindex e)⟩

end CrossedBraiding
end CatLib
