/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:05:06 +08:00
-/
module

public import CatLib.Models.SlTwo.SU2
public import CatLib.Models.VerlindeTwo.TruncatedTensor

/-! # Three-point blocks and the level-two quantum channels -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib

namespace SlTwo.SU2
variable (k : ℕ) (a b c : Weight k)

/-- A three-point block with the outgoing label at infinity, in the
algebraic recoupling category. -/
def threePoint :
    (line k c ⟶ line k a ⊗ line k b) ≃ₗ[ℂ]
      (𝟙_ (SU2 k) ⟶ (line k a ⊗ line k b) ⊗ (line k c)ᘁ) :=
  (Linear.homCongr ℂ (λ_ _).symm (Iso.refl _)).trans
    (tensorRightHomLinearEquiv ℂ _ (line k c) ((line k c)ᘁ) _)

/-- The sphere block recovers the full truncated tensor rule at every level. -/
theorem threePoint_rank :
    Module.finrank ℂ (𝟙_ (SU2 k) ⟶ (line k a ⊗ line k b) ⊗ (line k c)ᘁ) =
      fusion k a b c :=
  (threePoint k a b c).finrank_eq.symm.trans (multiplicity k a b c)

end SlTwo.SU2

namespace VerlindeTwo
open Weight

/-- Match the three quantum simple modules by their actual highest weights. -/
def highestEquiv : Weight ≃ SlTwo.Weight 2 where
  toFun a := ⟨highest a, by cases a <;> decide⟩
  invFun i := if i = 0 then vacuum else if i = 1 then spin else vector
  left_inv a := by cases a <;> decide
  right_inv := by decide

/-- All quantum Clebsch–Gordan channels agree with the ranks of the
three-point blocks, including the forbidden channels. -/
theorem channel_rank (a b c : Weight) :
    SlTwo.fusion 2 (highestEquiv a) (highestEquiv b) (highestEquiv c) =
      if channel a b c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> decide

/-- The two tensor decompositions are indexed by equivalent types. -/
def channelEquiv (a b : Weight) :
    {d // channel a b d} ≃
      {i // SlTwo.fusion 2 (highestEquiv a) (highestEquiv b) i = 1} :=
  highestEquiv.subtypeEquiv fun d => by simp [channel_rank]

end VerlindeTwo
end CatLib
