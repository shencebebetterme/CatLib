/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:56:15 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Branch
public import CatLib.FusionCategory.LagrangianMorphisms

/-! # Lifting invertibles through a simple vacuum -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits MonObj TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (R : C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)

include hR in
theorem unit_isIso (one : Module.finrank ℂ (R ⟶ R) ≤ 1) : IsIso η[R] := by
  have nz := hR.not_isZero
  have ne : η[R] ≠ 0 := by
    intro z
    apply nz
    apply IsZero.of_epi_eq_zero (λ_ R).hom
    rw [← MonObj.one_mul, z, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  let := FusionCategory.simpleUnit (C := C) ℂ
  have pos : 0 < Module.finrank ℂ (R ⟶ R) := Module.finrank_pos_iff_exists_ne_zero.mpr
    (show ∃ f : R ⟶ R, f ≠ 0 from ⟨𝟙 _, fun e => nz ((IsZero.iff_id_eq_zero _).mpr e)⟩)
  let : Simple R := (IsMultifusionCategory.semisimple ℂ R).simple_of_end_finrank_one ℂ
    (Nat.le_antisymm one pos)
  exact isIso_of_hom_simple ne

local notation "L" => LocalModules R
local notation "F" => Monad.free (rightModuleMonad R)

/-- If the vacuum has norm one then every involutive local line comes
from an involutive ambient line. -/
theorem lift_of_unit (one : Module.finrank ℂ (R ⟶ R) ≤ 1) :
    letI := LocalModules.braidedFusion ℂ R hR
    ∀ (w : (Skeleton L)ˣ), w ^ 2 = 1 →
      ∃ g : (Skeleton C)ˣ, Occurs g ((fromSkeleton L).obj w.val).obj.A ∧ g ^ 2 = 1 := by
  let := hR.1.1
  let := RightModules.rigid ℂ R hR.1.2
  let := RightModules.fusion ℂ R hR
  let := LocalModules.braidedFusion ℂ R hR
  let := unit_isIso R hR one
  intro w sq
  let W := ((fromSkeleton L).obj w.val).obj
  let E := (rightModuleMonad R).forget
  let f := Skeleton.monoidHom (F)
  have inj : Function.Injective f := by
    have h (X : Skeleton C) : toSkeleton (E.obj ((fromSkeleton _).obj (f X))) = X := by
      let V := (fromSkeleton C).obj X
      let e : E.obj ((fromSkeleton _).obj (f X)) ≅ V :=
        E.mapIso ((skeletonEquivalence _).counitIso.app ((F).obj V)) ≪≫
          whiskerLeftIso V (asIso η[R]).symm ≪≫ ρ_ V
      exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩).trans (toSkeleton_fromSkeleton_obj _)
    exact Function.LeftInverse.injective (g := fun Z => toSkeleton (E.obj ((fromSkeleton _).obj Z))) h
  have e : f (toSkeleton W.A) = Skeleton.monoidHom (IsLocalModule R).ι w.val := by
    apply toSkeleton_eq_toSkeleton_iff.mpr
    let u : (F).obj W.A ⟶ W := ⟨W.a,W.assoc.symm⟩
    have : IsIso (E.map u) := by
      change IsIso W.a
      have he : W.a = inv ((ρ_ W.A).inv ≫ W.A ◁ η[R]) := by
        apply (cancel_epi ((ρ_ W.A).inv ≫ W.A ◁ η[R])).mp
        rw [IsIso.hom_inv_id]
        exact W.unit
      rw [he]
      infer_instance
    let := isIso_of_reflects_iso u E
    exact ⟨(F).mapIso ((skeletonEquivalence _).counitIso.app W.A) ≪≫ asIso u⟩
  have sw : w.val ^ 2 = 1 := congrArg Units.val sq
  have sq' : (toSkeleton W.A) ^ 2 = 1 := inj (by rw [map_pow,e,← map_pow,sw,map_one,map_one])
  let g : (Skeleton C)ˣ := ⟨toSkeleton W.A, toSkeleton W.A,
    by simpa only [pow_two] using sq', by simpa only [pow_two] using sq'⟩
  exact ⟨g, (occurs_iff_class R hR w g).mpr e, Units.ext sq'⟩

end CatLib.ModularHeight
