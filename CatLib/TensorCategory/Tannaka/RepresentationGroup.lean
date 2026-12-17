/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:40:45 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.SuperTannakian
public import CatLib.TensorCategory.Tannaka.TensorAutTransport
public import Mathlib.RepresentationTheory.Tannaka

/-! # Recovering a finite group and its central involution

Mathlib identifies a finite group with the tensor automorphisms of
the forgetful functor to finite-dimensional modules. Whiskering this
identification with a tensor equivalence and with the inclusion of
finite-dimensional modules recovers the group of the given fiber functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Recover `G` from the underlying fiber functor of a tensor equivalence
with finite-dimensional representations of `G`. -/
def actionAutEquiv [Finite G] (E : C ≌ FDRep k G) [E.functor.Monoidal] :
    G ≃* TensorAut (underlying E.functor) := by
  let J := (ModuleCat.isFG k).ι
  let U := Action.forget (FGModuleCat k) G
  let e : G ≃* Aut (LaxMonoidalFunctor.of U) := TannakaDuality.FiniteGroup.equiv k G
  exact (e.trans (TensorAut.postEquiv U J)).trans (TensorAut.preEquiv E (U ⋙ J))

/-- Explicitly, the isomorphism acts on every representation by the group element. -/
theorem actionAutEquiv_apply [RightRigidCategory C] [Finite G]
    (E : C ≌ FDRep k G) [E.functor.Monoidal] (g : G) :
    actionAutEquiv E g = actionAut E.functor g := by
  apply TensorAut.ext
  intro X
  rfl

/-- A central involution acts by representation morphisms, which lift along
every full tensor functor into the representation category. -/
theorem actionAut_lifts [RightRigidCategory C] (L : C ⥤ FDRep k G) [L.Monoidal] [L.Full]
    (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1) :
    LiftsParity (actionAut L u) := by
  intro X
  let a := (groupParity (FGModuleCat k) u hu sq).app (L.obj X)
  refine ⟨L.preimage a, ?_⟩
  exact congrArg (fun f => f.hom.hom) (L.map_preimage a)

/-- Conjugation by an even tensor isomorphism identifies the two groups
together with the specified parity elements. -/
theorem exists_equiv_of_evenIso {F H : C ⥤ ModuleCat.{w} k} [F.Monoidal] [H.Monoidal]
    {z : TensorAut F} {t : TensorAut H} (i : F ≅ H) [i.hom.IsMonoidal]
    (even : ∀ X, z.asIso.hom.hom.app X ≫ i.hom.app X = i.hom.app X ≫ t.asIso.hom.hom.app X) :
    ∃ e : TensorAut F ≃* TensorAut H, e z = t := by
  let f : LaxMonoidalFunctor.of F ≅ LaxMonoidalFunctor.of H := LaxMonoidalFunctor.isoMk i
  refine ⟨Aut.autMulEquivOfIso f, TensorAut.ext fun X => ?_⟩
  change i.inv.app X ≫ z.asIso.hom.hom.app X ≫ i.hom.app X = t.asIso.hom.hom.app X
  rw [even, Iso.inv_hom_id_app_assoc]

end CatLib.Tannaka
