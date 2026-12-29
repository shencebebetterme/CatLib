/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:58:03 +08:00
-/
import CatLib.Models.SlTwo.GenericClebschGordan
import Mathlib.Analysis.Complex.Polynomial.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig

noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts

universe u

section Ordinary

variable {k I : Type u} [Field k] {D : Datum k I} (hq : ¬ IsOfFinOrder D.q)

include hq in
example : (WeightModule.restrict D).Full :=
  WeightModule.restrict_full hq

variable [Fintype I] [IsAlgClosed k] (hD : D.IsFiniteType) (h₂ : (2 : k) ≠ 0)
include hq hD h₂

example (Y : FiniteTypeOne D) :
    ∃ X : WeightModule D, Nonempty ((WeightModule.restrict D).obj X ≅ Y) := by
  let := WeightModule.restrict_isEquivalence hq hD h₂
  let F := WeightModule.restrict D
  exact ⟨F.objPreimage Y, ⟨F.objObjPreimageIso Y⟩⟩

example (X : WeightModule D) [Simple X] :
    ∃! x, Nonempty ((WeightModule.restrict D).obj X ≅ FiniteTypeOne.highestObject hq hD x) :=
  WeightModule.existsUnique_highestWeight hq hD h₂ X

end Ordinary

section Tensor

variable {k I : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Fintype I]
  {D : Datum k I} (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType)
include hq hD

example :
    ∃ F : WeightModule D ⥤ FiniteTypeOne D, F.Linear k ∧ F.IsEquivalence ∧
      Nonempty F.Monoidal :=
  ⟨WeightModule.restrict D, inferInstance, WeightModule.restrict_isEquivalence hq hD two_ne_zero,
    ⟨inferInstance⟩⟩

example (X Y : WeightModule D) :
    (WeightModule.characterRingEquiv hq hD (GrothendieckRing.of (X ⊗ Y))).val =
      FiniteTypeOne.formalCharacter hq ((WeightModule.restrict D).obj X) *
        FiniteTypeOne.formalCharacter hq ((WeightModule.restrict D).obj Y) := by
  rw [GrothendieckRing.of_tensor, map_mul, Subring.coe_mul,
    WeightModule.characterRingEquiv_of, WeightModule.characterRingEquiv_of]

example (X Y : WeightModule D) :
    ∃ (n : ℕ) (T : Fin n → WeightModule D),
      Nonempty (X ⊗ Y ≅ ⨁ T) ∧ ∀ i, Simple (T i) := by
  obtain ⟨n, T, _, e, s, _⟩ := WeightModule.tensor_decomposition hq hD X Y
  exact ⟨n, T, e, s⟩

end Tensor

section Strings
open CatLib.SlTwo.Generic

variable {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r : ℂ))
local notation "L" => V (datum irr) (infiniteOrder irr)

example (X : WeightModule (datum irr)) [Simple X] : ∃! n, Nonempty (X ≅ L n) :=
  existsUnique_string _ (infiniteOrder irr) X

example : Nonempty (L 2 ⊗ L 3 ≅ ⨁ fun i : Fin 3 => L (1 + 2*i.val)) :=
  tensorStrings _ (infiniteOrder irr) 2 1

example (n : ℕ) :
    (characterRingEquiv _ (infiniteOrder irr) (GrothendieckRing.of (L n))).val =
      LieTheory.RankOne.string n :=
  characterRingEquiv_cls _ (infiniteOrder irr) n

end Strings

#print axioms CatLib.QuantumGroup.Lusztig.exists_highestSimple_action
#print axioms CatLib.QuantumGroup.Lusztig.WeightModule.restrict_isEquivalence
#print axioms CatLib.QuantumGroup.Lusztig.WeightModule.classifiedBy_highestWeight
#print axioms CatLib.QuantumGroup.Lusztig.WeightModule.tensor_decomposition
#print axioms CatLib.QuantumGroup.Lusztig.WeightModule.characterRingEquiv
#print axioms CatLib.SlTwo.Generic.existsUnique_string
#print axioms CatLib.SlTwo.Generic.tensorStrings
