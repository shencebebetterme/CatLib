/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:13:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitEquivalence
public import CatLib.TensorCategory.Module.OrbitIdempotents
public import CatLib.TensorCategory.Module.MoritaTransport
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-! # Naturality of the orbit description of the dual unit

The bijection of action orbits induced by a module equivalence transports
the corresponding scalar transformations of the identity. Conjugation
on endofunctors therefore carries each coordinate projector on the dual
unit to the projector at the image orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite ModuleFunctor DualModuleCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M N : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] [Linear k M] [LinearModuleCategory C M k]
    [Category* N] [Abelian N] [MonoidalLeftAction C N] [Linear k N] [LinearModuleCategory C N k]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
    (E : ModuleEquivalence C M N)

/-- Applying the equivalence to an orbit scalar is the same as acting by the
transported scalar function. The field need not be algebraically closed. -/
theorem orbitScalars_natural (f : ActionOrbit k hM → k) (m : M) :
    E.toFunctor.map ((orbitScalars k hM f).asHom.hom.app m) =
      (orbitScalars k hN (f ∘ (E.orbitEquiv k hM hN).symm)).asHom.hom.app (E.toFunctor.obj m) := by
  let : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
  let g := f ∘ (E.orbitEquiv k hM hN).symm
  let a : E.toFunctor ⟶ E.toFunctor :=
    Functor.whiskerRight (orbitScalars k hM f).asHom.hom E.toFunctor
  let b : E.toFunctor ⟶ E.toFunctor :=
    Functor.whiskerLeft E.toFunctor (orbitScalars k hN g).asHom.hom
  have eq : a = b := by
    apply (actionComponent.directSum k hM).natTrans_ext
    intro i x hx
    change E.toFunctor.map ((orbitScalars k hM f).asHom.hom.app x) =
      (orbitScalars k hN g).asHom.hom.app (E.toFunctor.obj x)
    rw [orbitScalars_app k hM f i hx,
      orbitScalars_app k hN g _ ((E.actionComponent_iff k hM hN i x).mpr hx),
      E.toFunctor.map_smul]
    change f i • E.toFunctor.map (𝟙 x) = g (E.orbitEquiv k hM hN i) • 𝟙 (E.toFunctor.obj x)
    rw [E.toFunctor.map_id]
    simp [g]
  exact NatTrans.congr_app eq m

/-- The square holds in the category of module endofunctors, before passing
to the monoidal opposite or identifying the full algebra of unit endomorphisms. -/
theorem conjugation_orbitScalars (f : ActionOrbit k hM → k) :
    (conjugationUnitIso E).hom ≫ (ModuleFunctor.congr E E).functor.map
      (orbitScalars k hM f).asHom =
    (orbitScalars k hN (f ∘ (E.orbitEquiv k hM hN).symm)).asHom ≫
      (conjugationUnitIso E).hom := by
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext n
  rw [ModuleFunctor.comp_app, ModuleFunctor.comp_app, conjugation_map_app,
    E.orbitScalars_natural k hM hN]
  exact (orbitScalars k hN _).asHom.hom.naturality ((conjugationUnitIso E).hom.hom.app n)

/-- The tensor unit comparison of the actual dual equivalence intertwines the
orbit scalars of the dual units, including over nonsplitting fields. -/
theorem dual_unitEnd (f : ActionOrbit k hM → k) :
    letI := ModuleFunctor.linearOfAction k E.toModuleFunctor
    let F := (E.dualEquivalence k).functor
    Functor.LaxMonoidal.ε F ≫ F.map (unitOrbitScalars k hM f).asHom =
      (unitOrbitScalars k hN (f ∘ (E.orbitEquiv k hM hN).symm)).asHom ≫
        Functor.LaxMonoidal.ε F := by
  let := ModuleFunctor.linearOfAction k E.toModuleFunctor
  exact Quiver.Hom.unmop_inj (ObjectProperty.hom_ext _ (E.conjugation_orbitScalars k hM hN f))

/-- Coordinate projectors of the dual unit are permuted by the orbit bijection. -/
theorem dual_projector [DecidableEq (ActionOrbit k hM)] [DecidableEq (ActionOrbit k hN)]
    (i : ActionOrbit k hM) :
    letI := ModuleFunctor.linearOfAction k E.toModuleFunctor
    let F := (E.dualEquivalence k).functor
    Functor.LaxMonoidal.ε F ≫ F.map (unitOrbitScalars k hM (Pi.single i 1)).asHom =
      (unitOrbitScalars k hN (Pi.single (E.orbitEquiv k hM hN i) 1)).asHom ≫
        Functor.LaxMonoidal.ε F := by
  have h : (Pi.single i (1 : k)) ∘ (E.orbitEquiv k hM hN).symm =
      Pi.single (E.orbitEquiv k hM hN i) 1 := by
    ext j
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  simpa only [h] using E.dual_unitEnd k hM hN (Pi.single i 1)

open Limits Functor.LaxMonoidal

/-- The dual equivalence identifies any chosen splittings of the corresponding
unit projectors. The isomorphism intertwines both the inclusions and projections. -/
theorem dual_summand [DecidableEq (ActionOrbit k hM)] [DecidableEq (ActionOrbit k hN)]
    (i : ActionOrbit k hM) {X : DualModuleCategory C M k} {Y : DualModuleCategory C N k}
    (s : Retract X (𝟙_ _)) (t : Retract Y (𝟙_ _))
    (hs : s.r ≫ s.i = (unitOrbitScalars k hM (Pi.single i 1)).asHom)
    (ht : t.r ≫ t.i =
      (unitOrbitScalars k hN (Pi.single (E.orbitEquiv k hM hN i) 1)).asHom) :
    letI := ModuleFunctor.linearOfAction k E.toModuleFunctor
    let F := (E.dualEquivalence k).functor
    ∃! a : F.obj X ≅ Y,
      a.hom ≫ t.i ≫ ε F = F.map s.i ∧ (ε F ≫ F.map s.r) ≫ a.hom = t.r := by
  let := ModuleFunctor.linearOfAction k E.toModuleFunctor
  let F := (E.dualEquivalence k).functor
  let f := ε F ≫ F.map (s.r ≫ s.i)
  let U : StrongEpiMonoFactorisation f := {
    I := F.obj X, e := ε F ≫ F.map s.r, m := F.map s.i
    fac := by rw [Category.assoc, ← F.map_comp] }
  let V : StrongEpiMonoFactorisation f := {
    I := Y, e := t.r, m := t.i ≫ ε F
    fac := by
      unfold f
      rw [← Category.assoc, hs, ht]
      exact (E.dual_projector k hM hN i).symm }
  let u := U.toMonoIsImage
  let v := V.toMonoIsImage
  refine ⟨IsImage.isoExt u v, ⟨IsImage.isoExt_hom_m u v, IsImage.e_isoExt_hom u v⟩, ?_⟩
  intro b hb
  apply Iso.ext
  exact (cancel_mono V.m).mp (hb.1.trans (IsImage.isoExt_hom_m u v).symm)

end CatLib.ModuleEquivalence
