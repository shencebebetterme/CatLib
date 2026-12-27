/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:09:44 +08:00
-/
import CatLib.FusionCategory.Morita.PicardTransportFunctor
import CatLib.FusionCategory.Morita.PicardMonodromy

/-! Functorial changes and their action on negative central objects. -/

open CategoryTheory MonoidalCategory CatLib CatLib.PicardModule CatLib.FusionCenter
universe u z
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (M N : PicardModule k C)

local notation "R" => reverseBraided (A := C)

example : ((transportFunctor.{u,z} k C).obj M).IsEquivalence := inferInstance
example : ((transportFunctor.{u,z} k C).obj M).Monoidal := inferInstance
example (f : M ⟶ N) : ((transportFunctor.{u,z} k C).map f).IsMonoidal := inferInstance

example (e : ModuleEquivalence C M.carrier M.carrier) (Y : C) :
    ((transportFunctor.{u,z} k C).map (ofEquivalence e)).app ((R).obj Y) =
      M.centralTransport.map ((R).map (((TensorIdentityAut.monodromyHom C
        (M.autEquiv (Aut.of (asIso (ofEquivalence e)))))⁻¹).app Y)) := by
  rw [transportFunctor_map_aut, centralChange_negative]
