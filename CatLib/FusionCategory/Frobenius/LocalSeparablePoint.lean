/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:35:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExtendedBalance

/-! # Splitting the balanced multiplication from local separability

Evaluate the separability tensor in the localized balanced product.
Centrality and normalization survive by the two action formulas and
the product formula. Only the resulting point has to be descended.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind bimodAbelian
    scalarTower_columns

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "T" => Bar.step (total X) (Bimod.regular (Mon.mk (total X)))
local notation "U" => balanced X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "Z" => balancedColumn X
local notation "π" => Bimod.Hom.hom (balancedπ X)
local notation "j" => generators X
attribute [local instance] balancedModule balancedTower

open RingExtension BaseColumns
open scoped ScalarExtension
attribute [local instance] RingExtension.linear RingExtension.monoidalLinear

theorem splitAt_of_separable (S : Submonoid R)
    (h : GeneratedFreely X (Localization S))
    (hs : letI := BaseColumns.monObj X (Localization S) h
          IsSeparableAlgebraObject (ofObj ℂ (Localization S) X)) :
    SplitAt X S := by
  let L := Localization S
  let := BaseColumns.monObj X L h
  obtain ⟨s,hl,hm⟩ := hs
  let z := BaseColumns.unitMap X L h ≫ s
  apply splitAt_of_local_point X S h (evalPair X L (𝟙_ C) z)
  · rw [local_left_action X L h, local_right_action X L h]
    exact congrArg (evalPair X L X) (FiberPairing.central_of_bimodule hl)
  · rw [local_product X L h]
    change evalHom X L (𝟙_ C) ((BaseColumns.unitMap X L h ≫ s) ≫ BaseColumns.mulMap X L h) = _
    erw [Category.assoc, hm, Category.comp_id]
    exact evalHom_unitMap X L h

open ColoredBraid
variable (p : PivotalStructure C) {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)

/-- The local comparison uses just the two conclusions of Lemma 2.4. -/
theorem localLifting_of_lemma24
    (h : ∀ (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal], ¬ fullIdeal F ≤ m →
      ∃ hf : GeneratedFreely Q (Localization.AtPrime m),
        letI := BaseColumns.monObj Q (Localization.AtPrime m) hf
        IsSeparableAlgebraObject (ofObj ℂ (Localization.AtPrime m) Q)) :
    Dilation.LocalLifting F p := by
  apply localLifting_of_free_split p F
  intro m hm ha
  obtain ⟨hf,hs⟩ := h m ha
  exact ⟨hf, splitAt_of_separable Q m.primeCompl hf hs⟩

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
