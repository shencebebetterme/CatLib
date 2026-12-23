/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:43:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.RegularDual
public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.HopfAlgebra.LarsonRadfordInvolutive

/-! # Recognizing the canonical pivotal map by its traces -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

theorem trace_at_pairings {X : C} (P : Pairings X) (f : X ⟶ X) :
    (leftQuantumTrace (f ≫ P.liftIso.hom)).asHom =
      P.forward.coevaluation' ≫ f ▷ P.dual ≫ P.backward.evaluation' :=
  leftQuantumTrace_of_pairings P.forward P.backward f

/-- Transport a pivotal trace with an arbitrary endomorphism inserted. -/
theorem trace_image (F : C ⥤ D) [F.Monoidal] (V : PivotalPair C) (f : V.obj ⟶ V.obj) :
    (leftQuantumTrace (F.map f ≫ (image F V).lift.hom)).asHom =
      ε F ≫ F.map (leftQuantumTrace (f ≫ V.lift.hom)).asHom ≫ η F := by
  let P := Pairings.ofLift V.lift
  have h : V.lift.hom = P.liftIso.hom := congrArg Iso.hom (Pairings.liftIso_ofLift _).symm
  have j : (image F V).lift.hom = (push F P).liftIso.hom := (push_ofLift F V.lift).symm
  rw [j,h,trace_at_pairings,trace_at_pairings]
  change (ε F ≫ F.map P.forward.coevaluation' ≫ δ F V.obj P.dual) ≫
    F.map f ▷ F.obj P.dual ≫ μ F V.obj P.dual ≫ F.map P.backward.evaluation' ≫ η F = _
  simp only [Category.assoc,δ_natural_left_assoc,δ_μ_assoc,F.map_comp]

end CatLib.FusionCenter.PivotalPair

namespace CatLib.HopfIndicator.Regular
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open HopfAlgebra IntegralPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H

omit [FiniteDimensional k H] in
theorem close_end (V : PivotalPair (C)) (f : V.obj ⟶ V.obj) :
    unitEvaluation k H (leftQuantumTrace (f ≫ V.lift.hom)).asHom =
      LinearMap.trace k V.obj.V ((bidualAutomorphism V.lift).toLinearMap ∘ₗ f.hom.hom) :=
  trace_bidualMap _

variable [CharZero k] [IsSemisimpleRing H]

theorem square (x : H) : antipode k (antipode k x) = x :=
  DFunLike.congr_fun (antipode_sq_eq_one k H) x

/-- In characteristic zero the endomorphism trace pairing is nondegenerate
even for nonsplit semisimple representations. -/
theorem trace_detects {X : FiniteModuleRep k H} (f : X ⟶ X)
    (h : ∀ g : X ⟶ X, LinearMap.trace k X.V (f.hom.hom ∘ₗ g.hom.hom) = 0) : f = 0 := by
  obtain ⟨g,e⟩ := exists_generalizedInverse_of_semisimple (semisimpleModules k H) f
  have hi : IsIdempotentElem (f.hom.hom ∘ₗ g.hom.hom) := by
    have w : (g ≫ f) ≫ (g ≫ f) = g ≫ f := by rw [Category.assoc,e]
    exact congrArg (fun a => a.hom.hom) w
  have z := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi (h g)
  have w : g ≫ f = 0 := hom_ext (ModuleCat.hom_ext z)
  rwa [w,Limits.comp_zero,eq_comm] at e

theorem recognize (V : PivotalPair (C))
    (h : ∀ f : V.obj ⟶ V.obj,
      unitEvaluation k H (leftQuantumTrace (f ≫ V.lift.hom)).asHom =
        LinearMap.trace k V.obj.V f.hom.hom) :
    bidualAutomorphism V.lift = 1 := by
  let b : V.obj ⟶ V.obj :=
    ⟨ModuleCat.ofHom (bidualAutomorphism V.lift).toLinearMap,
      fun a x => (bidualAutomorphism_comm V.lift a x).trans (by rw [square]; rfl)⟩
  have w : b - 𝟙 _ = 0 := by
    apply trace_detects
    intro f
    change LinearMap.trace k V.obj.V
      (((bidualAutomorphism V.lift).toLinearMap - LinearMap.id) ∘ₗ f.hom.hom) = 0
    rw [LinearMap.sub_comp,map_sub,LinearMap.id_comp,← close_end,h,sub_self]
  exact LinearEquiv.toLinearMap_injective (congrArg (fun g => g.hom.hom) (sub_eq_zero.mp w))

section Transport
variable {K : Type u} [Ring K] [HopfAlgebra k K] [FiniteDimensional k K] [IsSemisimpleRing K]
local notation "D" => FiniteModuleRep k K
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable (F : FiniteModuleRep k H ⥤ FiniteModuleRep k K) [F.Monoidal] [F.Linear k]
  (i : FiniteModuleRep.forget k H ≅ F ⋙ FiniteModuleRep.forget k K)

omit [CharZero k] [FiniteDimensional k H] [FiniteDimensional k K]
    [IsSemisimpleRing H] [IsSemisimpleRing K] in
theorem scalar_transport (f : 𝟙_ (C) ⟶ 𝟙_ (C)) :
    unitEvaluation k K (ε F ≫ F.map f ≫ η F) = unitEvaluation k H f := by
  let a := unitEvaluation k H f
  have h : f = a • 𝟙 _ := ((unitEvaluation k H).symm_apply_apply f).symm
  suffices unitEvaluation k K (ε F ≫ F.map f ≫ η F) = a by exact this
  rw [h,F.map_smul,F.map_id,Linear.smul_comp,Category.id_comp,Linear.comp_smul,ε_η]
  exact (unitEvaluation k K).apply_symm_apply a

omit [CharZero k] [FiniteDimensional k H] [FiniteDimensional k K]
    [IsSemisimpleRing H] [IsSemisimpleRing K] in
omit [F.Monoidal] [F.Linear k] in
include i in
theorem ordinary_trace (X : FiniteModuleRep k H) (f : X ⟶ X) :
    LinearMap.trace k (F.obj X).V (F.map f).hom.hom = LinearMap.trace k X.V f.hom.hom := by
  let e : X.V ≃ₗ[k] (F.obj X).V := (i.app X).toLinearEquiv
  have he : e.conj f.hom.hom = (F.map f).hom.hom := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y,rfl⟩ := e.surjective x
    change e (f.hom.hom (e.symm (e y))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg (fun z => ModuleCat.Hom.hom z y) (i.hom.naturality f)
  rw [← he,LinearMap.trace_conj']

omit [FiniteDimensional k H] [IsSemisimpleRing H] in
include i in
/-- Preservation of the ordinary vector space pivot for a full tensor
functor identified over vector spaces, without a monoidal fiber isomorphism. -/
theorem canonical [F.Full] (V : PivotalPair (C)) (hv : bidualAutomorphism V.lift = 1) :
    bidualAutomorphism (image F V).lift = 1 := by
  apply recognize
  intro g
  obtain ⟨f,rfl⟩ := F.map_surjective (show F.obj V.obj ⟶ F.obj V.obj from g)
  rw [trace_image,scalar_transport,close_end,hv]
  exact (ordinary_trace F i V.obj f).symm

end Transport
end CatLib.HopfIndicator.Regular
