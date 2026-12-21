/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:09:46 +08:00
-/
module

public import CatLib.TensorCategory.RigidDetection
public import CatLib.TensorCategory.Module.PrecompositionExact
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # Lifting rigidity through an exact faithful monoidal functor -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteLift
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] [Category* D] [FiniteMultitensorCategory k D]
    (U : C ⥤ D) [U.Monoidal] [U.Faithful] [U.Additive] [U.Linear k]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]

omit [Linear k C] [FiniteAbelianCategory k C] [MonoidalCategory C] [U.Monoidal] [U.Linear k] in
include U in
theorem reflect (S : ShortComplex C) (h : (S.map U).ShortExact) : S.ShortExact :=
  ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful U).mp h.exact)
    (U.mono_of_mono_map h.mono_f) (U.epi_of_epi_map h.epi_g)

section
variable [MonoidalPreadditive C]
include U in
theorem multiring : MultiringCategory k C := by
  let := MonoidalLinear.ofFaithful k U
  refine { exact_left := ?_, exact_right := ?_ }
  · intro X S h
    let i : U ⋙ tensorLeft (U.obj X) ≅ tensorLeft X ⋙ U :=
      NatIso.ofComponents (fun Y => Functor.Monoidal.μIso U X Y)
        (fun f => Functor.LaxMonoidal.μ_natural_right U X f)
    apply reflect k U
    exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso i)).mp
      (MultiringCategory.exact_left (k := k) (U.obj X) _ (h.map_of_exact U))
  · intro X S h
    let i : U ⋙ tensorRight (U.obj X) ≅ tensorRight X ⋙ U :=
      NatIso.ofComponents (fun Y => Functor.Monoidal.μIso U Y X)
        (fun f => Functor.LaxMonoidal.μ_natural_left U f X)
    apply reflect k U
    exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso i)).mp
      (MultiringCategory.exact_right (k := k) (U.obj X) _ (h.map_of_exact U))
end

@[instance_reducible] def left [RightRigidCategory C] : LeftRigidCategory C := by
  let := monoidalPreadditive_of_faithful U
  let := multiring k U
  let : U.ReflectsIsomorphisms := ⟨fun f _ => by
    let := U.mono_of_mono_map (f := f) inferInstance
    let := U.epi_of_epi_map (f := f) inferInstance
    exact isIso_of_mono_of_epi f⟩
  exact leftRigidOfConservative k U (fun X => LocallyFinite.finite_length (k := k) X)

@[instance_reducible] def right [LeftRigidCategory C] : RightRigidCategory C := by
  let e := unmopEquiv C
  let : e.functor.Additive := inferInstanceAs (unmopFunctor C).Additive
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor C).Linear k)
  let : HasFiniteProducts Cᴹᵒᵖ := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let := abelianOfEquivalence e.functor
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  let := FiniteMultitensorCategory.reverseTensor k D
  let : (unmopFunctor C).IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  let : (mopFunctor D).IsEquivalence := inferInstanceAs (mopEquiv D).functor.IsEquivalence
  let : (reversedFunctor U).Faithful := by unfold reversedFunctor; infer_instance
  let : (reversedFunctor U).Additive := by unfold reversedFunctor; infer_instance
  let : (reversedFunctor U).Linear k := by unfold reversedFunctor; infer_instance
  let : PreservesFiniteLimits (reversedFunctor U) := by unfold reversedFunctor; infer_instance
  let : PreservesFiniteColimits (reversedFunctor U) := by unfold reversedFunctor; infer_instance
  let := left k (reversedFunctor U)
  refine { rightDual := fun X => ?_ }
  let Y := (ᘁ(mop X) : Cᴹᵒᵖ)
  exact { rightDual := Y.unmop, exact := {
    coevaluation' := (η_ Y (mop X)).unmop
    evaluation' := (ε_ Y (mop X)).unmop
    coevaluation_evaluation' := congrArg Quiver.Hom.unmop (ExactPairing.evaluation_coevaluation Y (mop X))
    evaluation_coevaluation' := congrArg Quiver.Hom.unmop (ExactPairing.coevaluation_evaluation Y (mop X)) } }

end CatLib.FiniteLift
