/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:19:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjustedEquivalence
public import CatLib.FusionCategory.Frobenius.MixedRibbonSplitting
public import CatLib.FusionCategory.Frobenius.ProductSlide

/-! # A common place for an action and its natural tensorators -/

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

open FusionMultiplicity FusionMultiplicity.Rules FusionCenter Filter Topology
attribute [local instance] RigidForm.fusion RigidForm.rigid RecouplingPresentation.monoidal
  RecouplingPresentation.linear finite_end

/-- The slide on the coevaluation recovers the ribbon axiom. -/
def ofSlides (t : BraidingTwist C) (u : Slides t) : RibbonStructure C where
  toBraidingTwist := t
  ribbon A := by
    apply (cancel_epi (ρ_ (Aᘁ : C)).hom).mp
    rw [← tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := A),
      ← tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := A),
      coevaluation_comp_rightAdjointMate]
    exact congrArg (tensorLeftHomEquiv (𝟙_ C) A (Aᘁ) (Aᘁ)).symm (u A (Aᘁ) (η_ A (Aᘁ)))

variable {G V : Type} [Group G] [Group.FG G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ G V)

/-- One finite set of bounds suffices for all the coefficients of the action,
the associator test and both realizations. -/
theorem action_bounds {D : Type*} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    {Z : D} (h : Dominates X) (k : Dominates Z) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ),
      (∀ x ∈ A, ‖κ x‖ ≤ 1) → PlaceBounded κ.toRingHom σ ∧ Nonempty (System C κ) ∧
        Nonempty (Four.Lift X κ) ∧ Nonempty (System D κ) := by
  have : Group.FG (GroupOn 4) := Group.fg_iff.mpr
    ⟨Set.range (generator 4),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  obtain ⟨R,a,l⟩ := generator_test σ
  obtain ⟨S,b,m⟩ := test_algebra (letters X X X)
  obtain ⟨T,c,n⟩ := test_algebra (Aut.toEnd.comp (Four.artin X))
  obtain ⟨U,d,q⟩ := test_algebra (letters Z Z Z)
  refine ⟨_,a.union (b.union (c.union d)),?_⟩
  intro ℓ v κ f
  obtain ⟨p,r,t⟩ := extend_algebra _ (n ℓ κ fun x y => f x (.inr (.inr (.inl y))))
  refine ⟨l ℓ κ (fun x y => f x (.inl y)),
    system_exists h (m ℓ κ fun x y => f x (.inr (.inl y))),⟨⟨p,r,?_,?_,?_⟩⟩,
    system_exists k (q ℓ κ fun x y => f x (.inr (.inr (.inr y))))⟩
  · rw [Four.u,t,MonoidHom.comp_apply,Four.artin,lift_generator]; rfl
  · rw [Four.v,t,MonoidHom.comp_apply,Four.artin,lift_generator]; rfl
  rw [Four.w,t,MonoidHom.comp_apply,Four.artin,lift_generator]; rfl

/-- All matrix coefficients used for the chosen action, the associator
test, and its two realizations are bounded at a single place. -/
theorem at_common_place {D : Type*} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    {Z : D} (h : Dominates X) (k : Dominates Z) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      PlaceBounded κ.toRingHom σ ∧ Nonempty (System C κ) ∧
        Nonempty (Four.Lift X κ) ∧ Nonempty (System D κ) := by
  obtain ⟨S,m,t⟩ := action_bounds σ h k
  obtain ⟨ℓ,u,κ,v⟩ := BoundedPlace.finite S m
  exact ⟨ℓ,u,κ,t ℓ κ v⟩

/-- The same adjustment is available at every place satisfying finitely
many integrality conditions. -/
theorem adjustment_bounds (r : RibbonStructure C) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ),
      (∀ x ∈ A, ‖κ x‖ ≤ 1) → ∃ s : System C κ,
      PlaceBounded κ.toRingHom σ ∧
      ∀ᶠ f in 𝓝 (1 : FreePair), PentagonWord f → Nonempty (Adjustment s f) := by
  let P := FusionCategory.recouplingPresentation ℂ C
  let br : BraidedCategory P.form.Space := BraidedCategory.ofFullyFaithful P.equiv.functor
  let : P.equiv.functor.Braided := {
    braided := fun X Y => by
      simp +instances [br, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  let : P.equiv.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := SimpleClass.fintype ℂ P.form.Space
  let := SimpleClass.fintype ℂ C
  obtain ⟨U,h⟩ := dominating P.form.Space
  obtain ⟨Z,k⟩ := dominating C
  obtain ⟨A,v,w⟩ := action_bounds σ h k
  refine ⟨A,v,?_⟩
  intro ℓ t κ l
  obtain ⟨b,⟨m⟩,⟨u⟩,⟨s⟩⟩ := w ℓ κ l
  refine ⟨s,b,?_⟩
  filter_upwards [Tree.eventually_adjustment m u h (r.pullback P.equiv.functor)] with f d w
  obtain ⟨g⟩ := d w
  exact ⟨Adjustment.transfer P.equiv.functor s g⟩

theorem adjusted_action (r : RibbonStructure C) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ) (s : System C κ),
      PlaceBounded κ.toRingHom σ ∧
      ∀ᶠ f in 𝓝 (1 : FreePair), PentagonWord f → Nonempty (Adjustment s f) := by
  obtain ⟨S,m,t⟩ := adjustment_bounds σ r
  obtain ⟨ℓ,u,κ,v⟩ := BoundedPlace.finite S m
  exact ⟨ℓ,u,κ,t ℓ κ v⟩

end Cable


end CatLib.Frobenius.Growth
