/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:54:41 +08:00
-/
module

public import CatLib.FusionCategory.CentralImage.Negative
public import CatLib.TensorCategory.Dominance.RightExact

/-! # Reconstructing a dominant central tensor functor using the inverse braiding -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe v u w
section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} {B : Type w} [Category.{v} C] [Category.{v} B]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k B]
    {F : C ⥤ B} [F.Monoidal] [F.Linear k] {I : B ⥤ C} (a : F ⊣ I)
local notation "L" => inducedUnitAlgebra a

theorem UnitCrossing.etale (p : UnitCrossing F) : IsConnectedEtaleAlgebraObject k (L).X := by
  let := (adjunction_additive a).1
  let := leftAction F
  exact ⟨⟨p.comm a,ModuleInternalHom.separable_endAlgebra k (unitInternalHom a)
    (IsMultifusionCategory.semisimple (k:=k))⟩, connected k a⟩

end

variable (k : Type*) [Field k]
    {C : Type u} {B : Type w} [Category.{v} C] [Category.{v} B]
    [MultitensorCategory k C] [BraidedCategory C] [FiniteMultitensorCategory k B]
    {F : C ⥤ B} [F.Monoidal] [F.Linear k] {I : B ⥤ C} (a : F ⊣ I)
local notation "L" => inducedUnitAlgebra a

/-- A dominant central functor with finite target recovers the target
as modules, monoidally for the inverse braiding. -/
theorem UnitCrossing.equivalence (p : UnitCrossing F) (dom : IsDominant F)
    {A : Mon C} [IsCommMonObj A.X] (e : (L) ≅ A) :
    let := RightModules.negativeMonoidal A.X
    ∃ E : B ≌ RightModules A.X, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let := dom.faithful_rightAdjoint a
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := modules_equivalence a
  let := modulesLinear k a
  let := p.comm a
  let := RightModules.negativeMonoidal (L).X
  let := RightModules.negativeMonoidal A.X
  let := p.negativeStrong a
  let := RightModules.restrictIsoEquivalenceNegativeMonoidal e.symm
  refine ⟨(modules a).asEquivalence.trans (RightModules.restrictIsoEquivalence e.symm), ?_, ?_⟩
  · exact inferInstanceAs (((modules a) ⋙ (RightModules.restrictIsoEquivalence e.symm).functor).Linear k)
  · exact ⟨inferInstanceAs ((modules a) ⋙ (RightModules.restrictIsoEquivalence e.symm).functor).Monoidal⟩

end CatLib.TensorFunctor
