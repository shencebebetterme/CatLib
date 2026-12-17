/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:46:01 +08:00
-/
module

public import CatLib.FusionCategory.Center.DrinfeldIsomorphism
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding

/-! # The two Drinfeld comparisons for arbitrary duality pairings

All duals in (8.36) may be independently chosen. Consecutive Drinfeld
comparisons for opposite braidings are inverse mates. This identifies
the right hand side of (8.36) without strictifying double duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Drinfeld's isomorphism with two specified right duals. -/
def drinfeld (X L U : C) [p : ExactPairing X L] [q : ExactPairing L U] : X ≅ U :=
  rightDualIso (exactPairing_swap X L) q

/-- The same comparison for the reverse braiding. -/
abbrev reverseDrinfeld (X L U : C) [ExactPairing X L] [ExactPairing L U] : X ≅ U :=
  @drinfeld C _ _ (reverseBraiding C) X L U _ _

theorem drinfeld_cap (X L U : C) [ExactPairing X L] [ExactPairing L U] :
    (drinfeld X L U).hom ▷ L ≫ ε_ L U = (β_ X L).hom ≫ ε_ X L :=
  rightDualIso_evaluation _ _

theorem drinfeld_cup (X L U : C) [ExactPairing X L] [ExactPairing L U] :
    (η_ X L ≫ (β_ L X).inv) ≫ L ◁ (drinfeld X L U).hom = η_ L U :=
  rightDualIso_coevaluation (exactPairing_swap X L) (inferInstance : ExactPairing L U)

theorem reverseDrinfeld_cap (X L U : C) [ExactPairing X L] [ExactPairing L U] :
    (reverseDrinfeld X L U).hom ▷ L ≫ ε_ L U = (β_ L X).inv ≫ ε_ X L :=
  @drinfeld_cap C _ _ (reverseBraiding C) X L U _ _

theorem reverseDrinfeld_cup (X L U : C) [ExactPairing X L] [ExactPairing L U] :
    (η_ X L ≫ (β_ X L).hom) ≫ L ◁ (reverseDrinfeld X L U).hom = η_ L U :=
  @drinfeld_cup C _ _ (reverseBraiding C) X L U _ _

/-- Consecutive Drinfeld isomorphisms for opposite braidings are inverse
mates, expressed without choices of dual identifications. -/
theorem drinfeld_mate (U L X R : C) [ExactPairing U L] [ExactPairing L X] [ExactPairing X R] :
    (reverseDrinfeld L X R).inv ▷ U ≫ ε_ U L = R ◁ (drinfeld U L X).hom ≫ ε_ X R := by
  apply (cancel_epi ((reverseDrinfeld L X R).hom ▷ U)).mp
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    ← whisker_exchange_assoc, reverseDrinfeld_cap, braiding_inv_naturality_right_assoc, drinfeld_cap]
  simp

/-- In the given pairings the inverse reverse comparison is the right dual
of the preceding ordinary Drinfeld map. -/
theorem reverseDrinfeld_inv_eq_mate (U L X R : C) [p : ExactPairing U L]
    [ExactPairing L X] [q : ExactPairing X R] :
    (reverseDrinfeld L X R).inv =
      @rightAdjointMate C _ _ U X ⟨L⟩ ⟨R⟩ (drinfeld U L X).hom := by
  let d : HasRightDual U := { rightDual := L }
  let e : HasRightDual X := { rightDual := R }
  have eq := (drinfeld_mate U L X R).trans (@rightAdjointMate_comp_evaluation C _ _ U X d e (drinfeld U L X).hom).symm
  apply (cancel_mono (λ_ L).inv).mp
  exact (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ U R d _).symm.trans
    ((congrArg (tensorRightHomEquiv R U L (𝟙_ C)) eq).trans (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ U R d _))

theorem reverseDrinfeld_mate (U L X R : C) [ExactPairing U L] [ExactPairing L X] [ExactPairing X R] :
    (drinfeld L X R).inv ▷ U ≫ ε_ U L = R ◁ (reverseDrinfeld U L X).hom ≫ ε_ X R :=
  @drinfeld_mate C _ _ (reverseBraiding C) U L X R _ _ _

theorem drinfeld_mate_inv (U L X R : C) [ExactPairing U L] [ExactPairing L X] [ExactPairing X R] :
    (reverseDrinfeld L X R).hom ▷ X ≫ ε_ X R = L ◁ (drinfeld U L X).inv ≫ ε_ U L := by
  apply (cancel_epi ((reverseDrinfeld L X R).inv ▷ X)).mp
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← whisker_exchange_assoc, drinfeld_mate, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]

theorem reverseDrinfeld_mate_inv (U L X R : C) [ExactPairing U L] [ExactPairing L X] [ExactPairing X R] :
    (drinfeld L X R).hom ▷ X ≫ ε_ X R = L ◁ (reverseDrinfeld U L X).inv ≫ ε_ U L :=
  @drinfeld_mate_inv C _ _ (reverseBraiding C) U L X R _ _ _

/-- The two ways of performing the Drinfeld comparison twice in a chain
of four right duals agree when the crossings have opposite signs. -/
theorem drinfeld_reverse_comm (U L X R V : C) [ExactPairing U L] [ExactPairing L X]
    [ExactPairing X R] [ExactPairing R V] :
    (reverseDrinfeld U L X).hom ≫ (drinfeld X R V).hom =
      (drinfeld U L X).hom ≫ (reverseDrinfeld X R V).hom := by
  let : HasRightDual R := { rightDual := V }
  have cancel (f g : U ⟶ V) (h : f ▷ R ≫ ε_ R V = g ▷ R ≫ ε_ R V) : f = g :=
    (cancel_mono (λ_ V).inv).mp <|
      (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := R) f).symm.trans
        ((congrArg (tensorRightHomEquiv U R V (𝟙_ C)) h).trans (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := R) g))
  apply cancel
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, drinfeld_cap,
    braiding_naturality_left_assoc, ← reverseDrinfeld_mate U L X R, ← braiding_naturality_right_assoc, ← drinfeld_cap U L X]
  rw [whisker_exchange_assoc, drinfeld_mate_inv L X R V]

end CatLib.Radford
