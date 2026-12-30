/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:16:33 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEightTensor
public import CatLib.FusionCategory.Braid.FixedSimples
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.NumberTheory.PrimitiveRootPairs

/-! # The two braidings on a fixed level-eight adjoint tensor category

The middle simple has every simple in its square with multiplicity one.
Since a linear tensor autoequivalence fixes the five simple classes, the
self-braiding traces distinguish individual braidings as well as their
equivalence classes. In particular the two orientations are the only
possible choices.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = table .adjointSU2Level8)
include h

/-- No tensor autoequivalence identifies different braidings on this tensor product. -/
theorem braided_equiv_iff_eq (b c : BraidedCategory C) :
    @IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b c ↔ b = c := by
  constructor
  · refine braiding_eq_of_fixed_simples ℂ (e 2) ?_ (fun i => (full_square h i).le) ?_ b c
    · intro i
      let X := (e 2).rep
      obtain ⟨g,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (show 0 < Module.finrank ℂ (i.rep ⟶ X ⊗ X) by rw [full_square h i]; decide)
      obtain ⟨p,eq⟩ := (IsMultifusionCategory.semisimple (k := ℂ) _).simple_map_retract n
      let v : Retract i.rep (X ⊗ X) := ⟨g,p,eq⟩
      exact ⟨2,⟨v.trans ((Iso.refl X) ⊗ᵢ (ρ_ X).symm).retract⟩⟩
    intro E _ _ _ i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact map_labels h h E j
  rintro rfl
  let := b
  exact (isBraidedEquivalent_iff_nonempty ℂ C C).mpr ⟨.refl⟩

theorem braiding_cases (b c : BraidedCategory C) :
    c = b ∨ c = @reverseBraiding C _ _ b := by
  rw [← braided_equiv_iff_eq h c b,← braided_equiv_iff_eq h c (@reverseBraiding C _ _ b)]
  exact (@tensor_iff_braided_or_reverse C C _ _ _ _ e h e h c b).mp ((tensor_iff h h).mpr rfl)

theorem not_braided_reverse [BraidedCategory C] :
    ¬ @IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ _ (reverseBraiding C) := by
  obtain ⟨r⟩ := ribbon h
  exact mt (reversed_iff h h r r).mp (Complex.primitive_ne_inv (by decide) (primitive h r))

theorem braiding_ne_reverse (b : BraidedCategory C) : b ≠ @reverseBraiding C _ _ b :=
  fun eq => @not_braided_reverse C _ _ e h b ((braided_equiv_iff_eq h _ _).mpr eq)

/-- Cardinality before quotienting by equivalences. -/
theorem card_braidings : Nat.card (BraidedCategory C) = 2 := by
  obtain ⟨b⟩ := admits_braiding h
  refine Nat.card_eq_two_iff.mpr ⟨b,@reverseBraiding C _ _ b,braiding_ne_reverse h b,?_⟩
  exact Set.eq_univ_of_forall fun c => by simpa using braiding_cases h b c

/-- Each orientation has precisely one ribbon enhancement. -/
theorem card_ribbonChoices : Nat.card (RibbonChoices C) = 2 := by
  let : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun _ => (unique_ribbon h).some
  exact (Nat.card_congr (Equiv.sigmaUnique _ _ : RibbonChoices C ≃ BraidedCategory C)).trans
    (card_braidings h)

end CatLib.RankFive.AdjointEight
