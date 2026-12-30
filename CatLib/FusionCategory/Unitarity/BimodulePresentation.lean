/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:07:18 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleEnveloping
public import CatLib.FusionCategory.Morita.EnvelopingModule
public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.FusionCategory.Unitarity.ReverseTensor
public import CatLib.FusionCategory.Unitarity.ModuleCarrier
public import CatLib.TensorCategory.Module.BimoduleSectionRestriction
public import CatLib.TensorCategory.Unitary.BimoduleSections
public import CatLib.TensorCategory.Unitary.Deligne

/-! # Unitarizing two commuting actions

Regard the actions as one action of the enveloping Deligne product.
On its unitary presentation the two sections and their commutation
isomorphism are unitary. Restriction also transports the full bimodule
equivalence, so the resulting comparison retains the interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCategory
open BimoduleCategory.Sections
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  DaggerCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4900
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
universe u v w t

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [UFC C] [UFC D]

/-- A single dagger on a finite semisimple bimodule model for which both
actions preserve adjoints and the interchange is unitary. -/
structure BimodulePresentation (M : FiniteSemisimpleBimoduleCategory.{w,v} ℂ C D) where
  model : FiniteSemisimpleBimoduleCategory.{u,v} ℂ C D
  [cstar : CStarCategory model.carrier]
  [leftAction : DaggerAction C model.carrier]
  [rightAction : DaggerAction Dᴹᵒᵖ model.carrier]
  interchange : UnitaryInterchange C D model.carrier
  comparison : BimoduleCategoryEquivalence C D M.carrier model.carrier

namespace BimodulePresentation
attribute [instance] cstar leftAction rightAction

/-- Any unitary Deligne presentation of the enveloping category suffices. -/
theorem of_enveloping {E : Type t} [Category.{v} E] [UFC E]
    {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal] (p : IsDeligneProduct ℂ J) (uJ : IsUnitary J)
    (M : FiniteSemisimpleBimoduleCategory.{w,v} ℂ C D) :
    ∃ P : BimodulePresentation.{w} M, P.model.carrier = M.carrier := by
  obtain ⟨_,_,⟨q⟩⟩ := M.exists_envelopingPresentation p
  obtain ⟨P,hP⟩ := Presentation.exists_same_carrier E M.semisimple
  let N := FiniteSemisimpleBimoduleCategory.sections p P.model P.model.semisimple
  let F := J ⋙ curriedActionMop E P.model
  let := left F
  let := right F
  let := bimodule F
  have h := daggerSections P.model uJ
  let e := LineatorRestriction.bimoduleEquivalence J q (presentation F) P.comparison.inverse
  exact ⟨{ model := N, cstar := P.cstar, leftAction := h.1, rightAction := h.2.1,
           interchange := h.2.2, comparison := e },hP⟩

open DeligneTensorProduct in
/-- Simultaneous unitarization on the original carrier, with both
object universes and the common hom universe arbitrary. -/
theorem exists_same_carrier (M : FiniteSemisimpleBimoduleCategory.{w,v} ℂ C D) :
    ∃ P : BimodulePresentation.{w} M, P.model.carrier = M.carrier := by
  let := UnitaryFusionCategory.reverseTensor D
  let := unitaryProduct C Dᴹᵒᵖ
  exact of_enveloping (isDeligneProduct_purePairs ℂ C Dᴹᵒᵖ) (Unitary.purePairs C Dᴹᵒᵖ) M

/-- A simultaneous unitary model in the object universe of the given bimodule. -/
theorem nonempty (M : FiniteSemisimpleBimoduleCategory.{w,v} ℂ C D) :
    Nonempty (BimodulePresentation.{w} M) :=
  ⟨(exists_same_carrier M).choose⟩

end BimodulePresentation
end CatLib.Unitary.Modules
