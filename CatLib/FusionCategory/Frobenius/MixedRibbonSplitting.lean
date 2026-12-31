/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:02:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedTwistTransport
public import CatLib.FusionCategory.Frobenius.MultiplicityRows
public import CatLib.FusionCategory.Frobenius.RecoupledCenter

/-! # Semisimple two-twist actions on every triple in a ribbon fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open FusionMultiplicity FusionMultiplicity.Rules FusionCenter
attribute [local instance] RigidForm.fusion RigidForm.rigid RecouplingPresentation.monoidal
  RecouplingPresentation.linear

omit [BraidedCategory C] in
theorem simple_line_iso (P : RecouplingPresentation ℂ C) (X : C) [Simple X] :
    ∃ a, Nonempty (X ≅ P.equiv.functor.obj (P.form.line a)) := by
  let E := P.equiv
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : Simple (E.functor.obj (E.inverse.obj X)) := Simple.of_iso (Y := X) (E.counitIso.app X)
  let : Simple (E.inverse.obj X) := E.functor.simple_of_simple_obj _
  obtain ⟨a,⟨e⟩⟩ := GradedVec.line_iso_simple ℂ (G := P.I) (E.inverse.obj X)
  exact ⟨a,⟨(E.counitIso.app X).symm ≪≫ E.functor.mapIso e.symm⟩⟩

theorem mixed_of_presentation (w : WeightedPentagons) (P : RecouplingPresentation ℂ C)
    [BraidedCategory P.form.Space] [P.equiv.functor.Braided] (r : RibbonStructure P.form.Space) :
    MixedSplitting C := by
  let : P.equiv.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨ℓ,h,κ,s,reg⟩ := Tree.regular r w
  intro A B D S _ _ _ _
  obtain ⟨a,⟨x⟩⟩ := simple_line_iso P A
  obtain ⟨b,⟨y⟩⟩ := simple_line_iso P B
  obtain ⟨c,⟨z⟩⟩ := simple_line_iso P D
  obtain ⟨d,⟨u⟩⟩ := simple_line_iso P S
  exact transport x y z u (Tree.line_splitting s a b c d reg)

theorem mixed_splitting (w : WeightedPentagons) (r : RibbonStructure C) :
    MixedSplitting C := by
  let P := FusionCategory.recouplingPresentation ℂ C
  let br : BraidedCategory P.form.Space := BraidedCategory.ofFullyFaithful P.equiv.functor
  let : P.equiv.functor.Braided := {
    braided := fun X Y => by
      simp +instances [br, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  exact mixed_of_presentation w P (r.pullback P.equiv.functor)

end Cable


end CatLib.Frobenius.Growth
