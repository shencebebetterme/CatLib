/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:45:18 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.SliceEnd
public import CatLib.TensorCategory.RelativeSequence.Recognition
public import CatLib.TwoCategory.ChangeAlgebra

/-! # The algebra presentation of a relative exact sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)


variable [i.Full] {m : M} {H : A} (t : ModuleInternalHom A m m H)

include lin in
/-- The ambient module is obtained by pushing forward the internal end
of any nonzero kernel object. This identifies the presenting algebra
including its multiplication and unit. -/
theorem slice_modules (e : Extends i T) (s : IsExact i T) (tr : TransitiveAction A M)
    (nz : ¬ IsZero m) :
    Nonempty (ModuleEquivalence B N (RightModules (i.mapMon.obj (endAlgebra t)).X)) := by
  have h := (e.normal_iff ⟨m,nz⟩).mp s.2
  have tb := e.transitive s.1 tr
  let x := (slice T).obj m
  choose U u using fun y : N => exists_rep (C:=B) k x y
  let b := fun y => (u y).some
  obtain ⟨w⟩ := slice_end i T lin t h (b x)
  let ex := ModuleWeight.exact k tb
  let := preservesFiniteColimits_of_exactAction b ex
  have gen := (generator_iff_composition_factors k ex x).mpr
    (fun j => tb x (slice_nonzero (T:=T) nz) j.rep)
  exact ⟨(reconstructionOfGenerator b gen).trans (TwoCategory.rightModulesEquivalence w.symm)⟩

end RelativeSequence
end CatLib
