/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:24:55 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.CochainTransport
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Transport of module cochains across universes

A degreewise linear equivalence `U n ≃ₗ[k] V n` can have a larger target
universe, for instance when `V n` is a space of families of arrows.
Lift `U` to that universe and transport the differential. Exactness of
`ModuleCat.uliftFunctor` identifies the original cohomology modules with
the cohomology of the transported complex by linear equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleTransport
open CategoryTheory

universe u v w
variable {k : Type w} [Ring k]

/-- Regard a linear equivalence across universes as an isomorphism after lifting. -/
def component {X : ModuleCat.{v} k} {Y : ModuleCat.{max v u} k} (e : X ≃ₗ[k] Y) :
    (ModuleCat.uliftFunctor.{u,v} k).obj X ≅ Y :=
  ((ULift.moduleEquiv : ULift.{u} X ≃ₗ[k] X).trans e).toModuleIso

variable {ι : Type*} [AddRightCancelSemigroup ι] [One ι]
  {U : ι → ModuleCat.{v} k} {V : ι → ModuleCat.{max v u} k}
  (d : ∀ n, U n ⟶ U (n + 1)) (sq : ∀ n, d n ≫ d (n + 1) = 0)
  (e : ∀ n, U n ≃ₗ[k] V n)

/-- Transport the differential by `e` in the larger universe. -/
def differential (n : ι) : V n ⟶ V (n + 1) :=
  CochainTransport.differential (fun i => (ModuleCat.uliftFunctor.{u,v} k).map (d i))
    (fun i => component.{u,v} (e i)) n

@[simp] theorem differential_apply (n : ι) (x : V n) :
    differential.{u,v} d e n x = e (n + 1) (d n ((e n).symm x)) := rfl

include sq in
/-- The transported differential still satisfies `d² = 0`. -/
theorem differential_sq (n : ι) :
    differential.{u,v} d e n ≫ differential.{u,v} d e (n + 1) = 0 :=
  CochainTransport.differential_sq (fun i => (ModuleCat.uliftFunctor.{u,v} k).map (d i))
    (fun i => by rw [← (ModuleCat.uliftFunctor.{u,v} k).map_comp, sq, Functor.map_zero])
    (fun i => component.{u,v} (e i)) n

variable [DecidableEq ι]

/-- The cochain complex on `V` with the transported differential. -/
abbrev complex : CochainComplex (ModuleCat.{max v u} k) ι :=
  CochainComplex.of V (differential.{u,v} d e) (differential_sq.{u,v} d sq e)

/-- Degreewise, the comparison from the lifted complex is `x ↦ e n x.down`. -/
def iso : ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj
    (CochainComplex.of U d sq) ≅ complex.{u,v} d sq e :=
  CochainTransport.mapOfIso d sq (ModuleCat.uliftFunctor.{u,v} k) ≪≫
    CochainTransport.iso (fun i => (ModuleCat.uliftFunctor.{u,v} k).map (d i))
      (fun i => by rw [← (ModuleCat.uliftFunctor.{u,v} k).map_comp, sq, Functor.map_zero])
      (fun i => component.{u,v} (e i))

@[simp] theorem iso_hom_f_apply (n : ι) (x : U n) :
    (iso.{u,v} d sq e).hom.f n (ULift.up x) = e n x := rfl

@[simp] theorem iso_inv_f_apply (n : ι) (x : V n) :
    (iso.{u,v} d sq e).inv.f n x = ULift.up ((e n).symm x) := rfl

/-- Exactness of universe lift identifies `Hⁿ(U)` with `Hⁿ(ULift U)`. -/
def liftHomologyEquiv {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} k) c) (n : ι) :
    K.homology n ≃ₗ[k] (((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex c).obj K).homology n :=
  ULift.moduleEquiv.symm.trans
    ((K.sc n).mapHomologyIso (ModuleCat.uliftFunctor.{u,v} k)).symm.toLinearEquiv

/-- The induced linear equivalence `Hⁿ(U) ≃ₗ[k] Hⁿ(V)` requires no resizing
assumptions on the ring or either space of cochains. -/
def homologyEquiv (n : ι) :
    (CochainComplex.of U d sq).homology n ≃ₗ[k] (complex.{u,v} d sq e).homology n :=
  (liftHomologyEquiv.{u,v} (CochainComplex.of U d sq) n).trans
    (HomologicalComplex.homologyMapIso (iso.{u,v} d sq e) n).toLinearEquiv

end CatLib.ModuleTransport
