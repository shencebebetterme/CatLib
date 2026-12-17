/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:31:53 +08:00
-/
module

public import CatLib.Modular.WZW.SecondLayerBlocks
public import CatLib.Modular.WZW.SecondLayerCharacter

/-! # Linkage for E₈ tensor products with the adjoint

The highest long root is the final fundamental weight, of level two.
Consequently an outer label has an interior partner exactly when its
last coordinate is positive. This controls indecomposable summands of
tensor products with the adjoint at every level where that label exists.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory MonoidalCategory Limits DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ}
local notation "L" => Weight E₈ k
local notation "A" => Weight E₈ (k+2)

theorem adjoint_small : ∀ i, E₈.adjointLabel i ≤ 1 := by
  rw [adjointLabel_E₈]
  decide

theorem dualCoxeter_gt_two : 2 < E₈.dualCoxeter := by decide

/-- The highest weight of the adjoint representation. -/
def adjoint (hk : 2 ≤ k) : L :=
  ⟨E₈.adjointLabel,E₈.level_adjointLabel.trans_le hk⟩

theorem adjoint_level (hk : 2 ≤ k) : E₈.level (adjoint hk).val = 2 :=
  E₈.level_adjointLabel

theorem adjoint_val (hk : 2 ≤ k) : (adjoint hk).val = Pi.single 7 1 :=
  adjointLabel_E₈

theorem first_wall_isolated (a b : A) (ha : E₈.level a.val = k+1)
    (w : E₈.WeylGroup) (h : E₈.affineRelated k w a.val b.val) : a = b :=
  E₈.first_wall_isolated k adjoint_small a b ha w h

theorem outer_partner (a : A) (b : L) (ha : E₈.level a.val = k+2) :
    (∃ w, E₈.affineRelated k w a.val b.val) ↔
      E₈.level b.val = k ∧ a.val = b.val + Pi.single 7 1 := by
  let c : A := ⟨b.val,b.property.trans (by omega)⟩
  have ne : a ≠ c := by
    intro h
    have e : a.val = b.val := congrArg Subtype.val h
    rw [e] at ha
    have := b.property
    omega
  rw [← adjointLabel_E₈]
  exact E₈.second_layer_partner k adjoint_small a c ha ne

theorem outer_regular_iff (a : A) (ha : E₈.level a.val = k+2) :
    (∃ b : L, ∃ w, E₈.affineRelated k w a.val b.val) ↔ 0 < a.val 7 := by
  constructor
  · rintro ⟨b,hb⟩
    rw [((outer_partner a b ha).mp hb).2]
    simp
  · intro h
    have le : E₈.adjointLabel ≤ a.val := by
      rw [adjointLabel_E₈]
      intro i
      by_cases e : i = 7
      · simpa [e] using Nat.succ_le_of_lt h
      · simp [e]
    let x := a.val - E₈.adjointLabel
    have e : a.val = x + E₈.adjointLabel := funext fun i => (Nat.sub_add_cancel (le i)).symm
    have lx : E₈.level x = k := by
      rw [e, E₈.level_add, E₈.level_adjointLabel] at ha
      omega
    refine ⟨⟨x,lx.le⟩,(outer_partner _ _ ha).mpr ⟨lx,?_⟩⟩
    rw [← adjointLabel_E₈]
    exact e

theorem outer_singular_row (a : A) (ha : E₈.level a.val = k+2) (hz : a.val 7 = 0) :
    E₈.character k a.val = 0 := by
  apply E₈.character_second_isolated k adjoint_small a ha
  intro le
  have h := le 7
  simp [adjointLabel_E₈,hz] at h

theorem outer_partner_row (a : A) (b : L) (ha : E₈.level a.val = k+2)
    (h : ∃ w, E₈.affineRelated k w a.val b.val) :
    E₈.character k a.val = -E₈.character k b.val := by
  obtain ⟨hb,e⟩ := (outer_partner a b ha).mp h
  exact E₈.character_second_pair k b a hb (e.trans (by rw [adjointLabel_E₈]))

/-- All indecomposable summands are either simple or supported on one
interior label of level k and its translate by the adjoint label. -/
theorem adjoint_decomposition (hk : 2 ≤ k) (a : L) :
    ∃ n : ℕ, ∃ V : Fin n → E₈.TypeOneModules k,
      Nonempty (a.integrableModule ⊗ (adjoint hk).integrableModule ≅ ⨁ V) ∧
      ∀ i, Indecomposable (V i) ∧
        ((∃ b : A, Nonempty (V i ≅ b.secondModule (le_trans (by decide) hk) dualCoxeter_gt_two)) ∨
          SecondBlock (le_trans (by decide) hk) dualCoxeter_gt_two (V i)) := by
  have ha : BoundedAbove a.integrableModule k := a.levelBound
  have hb : BoundedAbove (adjoint hk).integrableModule 2 :=
    (show BoundedAbove (adjoint hk).integrableModule (E₈.level (adjoint hk).val)
      from (adjoint hk).integrable_level).mono (adjoint_level hk).le
  exact (ha.tensor hb).second_decomposition (le_trans (by decide) hk) dualCoxeter_gt_two adjoint_small

end CatLib.WZW.TypeE8
