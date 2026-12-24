/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:13:27 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableFunctor
public import CatLib.CategoryTheory.KaroubiComparison
public import CatLib.TwoCategory.Condensation.Cat

/-! # The comparison criterion for a separable right adjoint

Chen, Proposition 3.5 and Corollary 3.6, in arbitrary universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.FunctorSeparation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- A fully faithful functor followed by a separable functor is separable. -/
def whisker {K : D ⥤ E} {U : E ⥤ C} (ff : K.FullyFaithful)
    (s : FunctorSeparation U) : FunctorSeparation (K ⋙ U) where
  lift f := ff.preimage (s.lift f)
  retract f := by rw [Functor.comp_map,s.retract,ff.preimage_map]
  pre f g := by
    apply ff.map_injective
    rw [ff.map_preimage,K.map_comp,ff.map_preimage,Functor.comp_map,s.pre]
  post f g := by
    apply ff.map_injective
    rw [ff.map_preimage,K.map_comp,ff.map_preimage,Functor.comp_map,s.post]

/-- Splitting the counit gives a preimage for every algebra homomorphism.
Its algebra compatibility is exactly the equation needed to recover the
underlying arrow after applying the right adjoint. -/
def comparisonFullyFaithful (s : FunctorSeparation G) :
    (Monad.comparison adj).FullyFaithful where
  preimage {X Y} f := (s.sectionOfRight adj).app X ≫ F.map f.f ≫ adj.counit.app Y
  map_preimage {X Y} f := by
    apply Monad.Algebra.Hom.ext
    have eq : G.map (F.map f.f) ≫ G.map (adj.counit.app Y) =
        G.map (adj.counit.app X) ≫ f.f := f.h
    have e : (s.sectionOfRight adj).app X ≫ adj.counit.app X = 𝟙 X :=
      NatTrans.congr_app (s.section_counit adj) X
    change G.map (_ ≫ _ ≫ _) = _
    rw [G.map_comp,G.map_comp,eq,← Category.assoc,← G.map_comp,e,G.map_id,Category.id_comp]
  preimage_map {X Y} f := by
    have e : (s.sectionOfRight adj).app X ≫ adj.counit.app X = 𝟙 X :=
      NatTrans.congr_app (s.section_counit adj) X
    change _ ≫ F.map (G.map f) ≫ _ = _
    rw [adj.counit_naturality,← Category.assoc,e,Category.id_comp]

theorem comparison_retracts (s : MonadSeparation adj.toMonad) (Y : adj.toMonad.Algebra) :
    ∃ X, Nonempty (Retract Y ((Monad.comparison adj).obj X)) :=
  ⟨F.obj Y.A,⟨s.freeRetract Y⟩⟩

theorem of_comparison (s : MonadSeparation adj.toMonad)
    (ff : (Monad.comparison adj).FullyFaithful) : Nonempty (FunctorSeparation G) :=
  ⟨whisker ff (ofRetract s.counitSection _ s.counitSection_counit)⟩

/-- Proposition 3.5 with equivalence on idempotent completions. -/
theorem iff_comparison :
    Nonempty (FunctorSeparation G) ↔ Nonempty (MonadSeparation adj.toMonad) ∧
      (karoubiMap (Monad.comparison adj)).IsEquivalence := by
  constructor
  · rintro ⟨s⟩
    exact ⟨⟨s.monad adj⟩,karoubiEquivalence _ (s.comparisonFullyFaithful adj)
      (comparison_retracts adj (s.monad adj))⟩
  · rintro ⟨⟨s⟩,e⟩
    exact of_comparison adj s (fullyFaithfulOfKaroubi _ (Functor.FullyFaithful.ofFullyFaithful _))

/-- Corollary 3.6 needs idempotent completeness only in the source
of the right adjoint. -/
theorem iff_monadic [IsIdempotentComplete D] :
    Nonempty (FunctorSeparation G) ↔ Nonempty (MonadSeparation adj.toMonad) ∧
      (Monad.comparison adj).IsEquivalence := by
  constructor
  · rintro ⟨s⟩
    exact ⟨⟨s.monad adj⟩,equivalenceOfRetracts _ (s.comparisonFullyFaithful adj)
      (comparison_retracts adj (s.monad adj))⟩
  · rintro ⟨⟨s⟩,e⟩
    exact of_comparison adj s (Functor.FullyFaithful.ofFullyFaithful _)

/-- Lemma 3.2 for an arbitrary monad, with the original multiplication. -/
theorem iff_forget (T : Monad C) :
    Nonempty (MonadSeparation T) ↔ Nonempty (FunctorSeparation T.forget) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨ofRetract s.counitSection _ s.counitSection_counit⟩
  · rintro ⟨s⟩
    let p := s.monad T.adj
    have e (X : C) : T.adj.toMonad.μ.app X = T.μ.app X := by
      change T.map (𝟙 (T.obj X)) ≫ T.μ.app X = _
      rw [T.map_id,Category.id_comp]
    refine ⟨⟨p.sectionMap,fun X => ?_,fun X => ?_,fun X => ?_⟩⟩
    · rw [← e]; exact p.section_mul X
    · rw [← e,← e]; exact p.left_linear X
    · rw [← e]; exact p.right_linear X

end CatLib.FunctorSeparation
