/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:56:48 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Orbit
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.RepresentationTheory.Basic

/-! # The stabilizer extension and its multiplicity representation (EGNO 4.15.8–9)

A lift consists of a group element and a chosen isomorphism from the translate
of `X` to `X`. Its action on `Hom(X,Y)` uses the inverse of this isomorphism.
Consequently the central embedding sends a scalar to the **inverse** scalar
multiple of the unit comparison, giving weight one on the multiplicity space.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false

/-- The group of lifts of elements stabilizing the isomorphism class of `X`. -/
structure StabilizerLift (G : Type*) [Group G] {C : Type*} [Category* C]
    [CategoricalGroupAction G C] (X : C) where
  /-- The acting element. -/
  g : G
  /-- A chosen identification of the translate with the original object. -/
  iso : (act C g).obj X ≅ X

namespace StabilizerLift
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C] {X : C}

/-- Lifts are determined by the group element and their inverse isomorphism. -/
theorem ext_inv {a b : StabilizerLift G X} (h : a.g = b.g)
    (w : a.iso.inv ≫ eqToHom (congrArg (fun g => (act C g).obj X) h) = b.iso.inv) : a = b := by
  obtain ⟨g, e⟩ := a
  obtain ⟨j, d⟩ := b
  change g = j at h
  subst j
  have he : e.symm = d.symm := Iso.ext (by simpa using w)
  exact congrArg (StabilizerLift.mk g) (congrArg Iso.symm he)

instance : One (StabilizerLift G X) := ⟨⟨1, (oneIso G C).app X⟩⟩

instance : Mul (StabilizerLift G X) where
  mul a b := ⟨a.g * b.g, ((mulIso C a.g b.g).app X).symm ≪≫
    (act C a.g).mapIso b.iso ≪≫ a.iso⟩

@[simp] theorem mul_g (a b : StabilizerLift G X) : (a * b).g = a.g * b.g := rfl

@[simp] theorem one_g (G : Type*) [Group G] [CategoricalGroupAction G C] (X : C) :
    (1 : StabilizerLift G X).g = 1 := rfl

theorem mul_iso_inv (a b : StabilizerLift G X) :
    (a * b).iso.inv = a.iso.inv ≫ (act C a.g).map b.iso.inv ≫ (mulIso C a.g b.g).hom.app X := by
  exact Category.assoc a.iso.inv ((act C a.g).map b.iso.inv) ((mulIso C a.g b.g).hom.app X)

theorem one_iso_inv (G : Type*) [Group G] [CategoricalGroupAction G C] (X : C) :
    (1 : StabilizerLift G X).iso.inv = (oneIso G C).inv.app X := rfl

theorem assoc (a b c : StabilizerLift G X) : (a * b) * c = a * (b * c) := by
  refine ext_inv (mul_assoc a.g b.g c.g) ?_
  simp only [mul_iso_inv, mul_g, Category.assoc, Functor.map_comp]
  rw [← (mulIso C a.g b.g).hom.naturality_assoc c.iso.inv, mulIso_assoc]
  rfl

theorem right_unit (a : StabilizerLift G X) : a * 1 = a := by
  refine ext_inv (mul_one a.g) ?_
  rw [mul_iso_inv, one_iso_inv]
  change (a.iso.inv ≫ (act C a.g).map ((oneIso G C).inv.app X) ≫
    (mulIso C a.g 1).hom.app X) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← map_oneIso, ← Functor.map_comp,
    Iso.inv_hom_id_app]
  exact (a.iso.inv ≫= (act C a.g).map_id X).trans (Category.comp_id _)

/-- The comparison defining the inverse lift, before pulling it back by `T g`. -/
def inverseComparison (a : StabilizerLift G X) :
    (act C a.g).obj ((act C a.g⁻¹).obj X) ≅ (act C a.g).obj X :=
  (mulIso C a.g a.g⁻¹).app X ≪≫
    eqToIso (congrArg (fun g => (act C g).obj X) (mul_inv_cancel a.g)) ≪≫
    (oneIso G C).app X ≪≫ a.iso.symm

instance : Inv (StabilizerLift G X) where
  inv a := ⟨a.g⁻¹, (act C a.g).preimageIso (inverseComparison a)⟩

theorem right_inv (a : StabilizerLift G X) : a * a⁻¹ = 1 := by
  refine ext_inv (mul_inv_cancel a.g) ?_
  rw [mul_iso_inv, one_iso_inv]
  change (a.iso.inv ≫ (act C a.g).map ((act C a.g).preimage (inverseComparison a).inv) ≫
    (mulIso C a.g a.g⁻¹).hom.app X) ≫ _ = _
  rw [Functor.map_preimage]
  simp [inverseComparison]

instance : Group (StabilizerLift G X) := Group.ofRightAxioms assoc right_unit right_inv

section Projection
variable (G : Type*) [Group G] [CategoricalGroupAction G C] [HasZeroMorphisms C] (X : C) [Simple X]

/-- Forget the identification and retain the element in the stabilizer. -/
def proj : StabilizerLift G X →* simpleStabilizer G X where
  toFun a := ⟨a.g, (mem_simpleStabilizer_iff G X a.g).mpr ⟨a.iso⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem proj_surjective : Function.Surjective (proj G X) := by
  intro g
  obtain ⟨e⟩ := (mem_simpleStabilizer_iff G X g.val).mp g.property
  exact ⟨⟨g.val, e⟩, rfl⟩

end Projection

section Scalars
variable {k : Type*} [Field k] [Abelian C] [Linear k C]

/-- Multiply the inverse of the identification by a unit of the base field. -/
def scale (r : kˣ) (a : StabilizerLift G X) : StabilizerLift G X where
  g := a.g
  iso := {
    hom := (↑(r⁻¹) : k) • a.iso.hom
    inv := (r : k) • a.iso.inv
    hom_inv_id := by simp [Linear.comp_smul, Linear.smul_comp, smul_smul]
    inv_hom_id := by simp [Linear.comp_smul, Linear.smul_comp, smul_smul] }

theorem scale_mul (r : kˣ) (a b : StabilizerLift G X) : scale r a * b = scale r (a * b) := by
  refine ext_inv rfl ?_
  rw [eqToHom_refl, Category.comp_id, mul_iso_inv]
  change ((r : k) • a.iso.inv) ≫ _ = (r : k) • (a * b).iso.inv
  rw [Linear.smul_comp, mul_iso_inv]
  rfl

theorem mul_scale [∀ g : G, (act C g).Linear k] (r : kˣ) (a b : StabilizerLift G X) :
    a * scale r b = scale r (a * b) := by
  refine ext_inv rfl ?_
  rw [eqToHom_refl, Category.comp_id, mul_iso_inv]
  change a.iso.inv ≫ (act C a.g).map ((r : k) • b.iso.inv) ≫ _ = (r : k) • (a * b).iso.inv
  rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, mul_iso_inv]
  rfl

theorem scale_scale (r s : kˣ) (a : StabilizerLift G X) : scale r (scale s a) = scale (r * s) a := by
  refine ext_inv rfl ?_
  rw [eqToHom_refl, Category.comp_id]
  exact smul_smul (r : k) (s : k) a.iso.inv

end Scalars

section ScalarHom
variable (k G : Type*) [Field k] [Group G] [CategoricalGroupAction G C] [Abelian C] [Linear k C]
    (X : C)

/-- The weight-one convention embeds `r` using the inverse scalar times the unit comparison. -/
def scalar : kˣ →* StabilizerLift G X where
  toFun r := scale r 1
  map_one' := by
    refine ext_inv rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    exact one_smul k _
  map_mul' r s := by rw [scale_mul, one_mul, scale_scale]

@[simp] theorem scalar_g (r : kˣ) : (scalar k G X r).g = 1 := rfl

theorem scalar_iso_inv (r : kˣ) :
    (scalar k G X r).iso.inv = (r : k) • (oneIso G C).inv.app X := rfl

theorem scalar_iso_hom (r : kˣ) :
    (scalar k G X r).iso.hom = (↑(r⁻¹) : k) • (oneIso G C).hom.app X := rfl

theorem scalar_mul (r : kˣ) (a : StabilizerLift G X) : scalar k G X r * a = scale r a := by
  change scale r 1 * a = _
  rw [scale_mul, one_mul]

theorem mul_scalar [∀ g : G, (act C g).Linear k] (a : StabilizerLift G X) (r : kˣ) :
    a * scalar k G X r = scale r a := by
  change a * scale r 1 = _
  rw [mul_scale, mul_one]

end ScalarHom

section Multiplicity
variable (k : Type*) [Field k] [Abelian C] [Linear k C] [∀ g : G, (act C g).Linear k]
    (X : C) (Y : EquivariantObject G C)

/-- Act on a multiplicity vector by translating its arrow and identifying
the two endpoints by the lift and the equivariant structure. -/
def multiplicityMap (a : StabilizerLift G X) : Module.End k (X ⟶ Y.obj) :=
  (Linear.leftComp k Y.obj a.iso.inv).comp
    (EquivariantObject.homActObjEquiv k X Y a.g).toLinearMap

theorem multiplicityMap_apply (a : StabilizerLift G X) (f : X ⟶ Y.obj) :
    multiplicityMap k X Y a f = a.iso.inv ≫ (act C a.g).map f ≫ (Y.u a.g).hom := by
  simp only [multiplicityMap, LinearMap.comp_apply, Linear.leftComp_apply,
    LinearEquiv.coe_coe, EquivariantObject.homActObjEquiv_apply]

/-- The stabilizer extension acts linearly on the multiplicity space of `X`
in the underlying object of `Y`. The action exists without simplicity or finiteness. -/
def multiplicityRepresentation : Representation k (StabilizerLift G X) (X ⟶ Y.obj) where
  toFun := multiplicityMap k X Y
  map_one' := by
    apply LinearMap.ext
    intro f
    rw [multiplicityMap_apply, one_iso_inv]
    change (oneIso G C).inv.app X ≫ (act C (1 : G)).map f ≫ (Y.u 1).hom = f
    rw [Y.u_one, (oneIso G C).hom.naturality, Iso.inv_hom_id_app_assoc]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    change multiplicityMap k X Y (a * b) f = multiplicityMap k X Y a (multiplicityMap k X Y b f)
    simp only [multiplicityMap_apply, mul_iso_inv, mul_g, Functor.map_comp, Category.assoc]
    rw [← (mulIso C a.g b.g).hom.naturality_assoc f, Y.mul]
    rfl

theorem multiplicityRepresentation_apply (a : StabilizerLift G X) (f : X ⟶ Y.obj) :
    multiplicityRepresentation k X Y a f =
      a.iso.inv ≫ (act C a.g).map f ≫ (Y.u a.g).hom :=
  multiplicityMap_apply k X Y a f

/-- Weight one in the convention of EGNO 4.15.8. -/
@[simp] theorem multiplicityRepresentation_scalar (r : kˣ) (f : X ⟶ Y.obj) :
    multiplicityRepresentation k X Y (scalar k G X r) f = (r : k) • f := by
  rw [multiplicityRepresentation_apply, scalar_iso_inv]
  change ((r : k) • (oneIso G C).inv.app X) ≫ (act C (1 : G)).map f ≫ (Y.u 1).hom = _
  rw [Linear.smul_comp, Y.u_one, (oneIso G C).hom.naturality, Iso.inv_hom_id_app_assoc]
  rfl

end Multiplicity

end StabilizerLift
end CatLib.CategoricalGroupAction
