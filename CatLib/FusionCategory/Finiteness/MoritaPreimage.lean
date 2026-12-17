/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:23:21 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MoritaClasses
public import CatLib.TensorCategory.Module.MoritaCompositionWitness
public import CatLib.TensorCategory.Module.DualCenterBraiding

/-! # Recovering an indecomposable module from its Morita image

The object part of the Morita two-equivalence gives a finite exact
preimage. The comparison on module endofunctors proves that this
preimage is nonzero and indecomposable. We keep the equivalence on
the mixed category as well as the comparison on the duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleModuleModel
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction DualModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
universe u v
variable {k : Type u} [Field k]
    {C : Type u} [Category.{u} C] [FusionCategory k C]
    {M : Type u} [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (ss : ∀ m : M, IsFiniteSemisimple m) (nz : Nonempty (SimpleClass M))
    {R : Type v} [Category.{u} R] [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    {L : Type*} [Category* L] [FusionCategory k L]
local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ

include ss nz in
theorem moritaPreimage [MonoidalLeftAction D R]
    (lin : letI := reverseFiniteMultitensorOfExact k (show IsExactModuleAction C M from fun _ _ _ => projective_of_semisimple ss _)
      LinearModuleCategory D R k)
    (ex : IsExactModuleAction D R)
    (t : letI := reverseFiniteMultitensorOfExact k (show IsExactModuleAction C M from fun _ _ _ => projective_of_semisimple ss _)
      MoritaDualEquivalence (C := D) («D» := L) k R) :
    ∃ N : SemisimpleModuleModel.{max u v} k C,
      Nonempty (ModuleEquivalence D R (RightExactModuleFunctor C M N.carrier k)) ∧
      Nonempty (MoritaDualEquivalence (C := C) («D» := L) k N.carrier) := by
  let em : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  let d := reverseFiniteMultitensorOfExact k em
  let : RigidCategory D := d.rigid
  let m := Classical.choice nz
  have faithful := DualModuleCategory.faithful_of_nonzero k (C := C) (M := M) ⟨m.rep,Simple.not_isZero m.rep⟩
  obtain ⟨N,catN,abN,kN,actN,finN,linN,en,⟨T⟩⟩ :=
    moritaEssentiallySurjective k em faithful R lin ex
  let := RightExactModuleFunctor.abelian k C M N
  let := precompositionLinearModuleCategory k em en
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let et := t.transport T
  let E := moritaHomEquivalence k M em en en faithful
  let : E.functor.Monoidal := moritaHom_monoidal k M en
  let : E.functor.Linear k := moritaHom_linear k M en en
  let q := MoritaDualEquivalence.ofEndComparison E et
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let sn := en.semisimple k
  exact ⟨⟨N, sn, q.nonempty_simples sn, q.indecomposable sn⟩, ⟨T⟩, ⟨q⟩⟩

end CatLib.SemisimpleModuleModel
