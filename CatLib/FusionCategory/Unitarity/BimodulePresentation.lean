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
public import CatLib.FusionCategory.Unitarity.SemisimplePresentation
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
    Nonempty (BimodulePresentation.{max t v} M) := by
  obtain ⟨_,_,⟨q⟩⟩ := M.exists_envelopingPresentation p
  obtain ⟨P⟩ := Presentation.nonempty E M.semisimple
  let N := FiniteSemisimpleBimoduleCategory.sections p P.model P.model.semisimple
  let F := J ⋙ curriedActionMop E P.model
  let := left F
  let := right F
  let := bimodule F
  have h := daggerSections P.model uJ
  let e := LineatorRestriction.bimoduleEquivalence J q (presentation F) P.comparison.inverse
  exact ⟨{ model := N, cstar := P.cstar, leftAction := h.1, rightAction := h.2.1,
           interchange := h.2.2, comparison := e }⟩

open DeligneTensorProduct in
/-- Simultaneous unitarization over two unitary fusion categories. -/
theorem nonempty {A B : Type 1} [Category.{0} A] [Category.{0} B] [UFC A] [UFC B]
    (M : FiniteSemisimpleBimoduleCategory.{w,0} ℂ A B) :
    Nonempty (BimodulePresentation.{1} M) := by
  let := UnitaryFusionCategory.reverseTensor B
  let := unitaryProduct A Bᴹᵒᵖ
  exact of_enveloping (isDeligneProduct_purePairs ℂ A Bᴹᵒᵖ) (Unitary.purePairs A Bᴹᵒᵖ) M

end BimodulePresentation
end CatLib.Unitary.Modules
