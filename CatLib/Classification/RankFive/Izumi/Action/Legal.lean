/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:17:35 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Gauge

/-! # Reducing the vertex equations to admissible channels -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Coeff

def Legal (a b c d x y : Label) (i j k l : Fin 6) : Prop :=
  i.val < rule .six a b x ∧ j.val < rule .six x c d ∧
  k.val < rule .six b c y ∧ l.val < rule .six a y d

variable {a b c d x y : Label} {i j k l : Fin 6}

theorem support (h : entry a b c d x y i j k l ≠ 0) : Legal a b c d x y i j k l := by
  have p := (recoupling .six).supportF a b c d (x,i,j) (y,k,l) h
  simpa [Rules.leftValid,Rules.rightValid,rules,VariableSlots.rules,channels,and_assoc,Legal] using p

theorem value_entry (h : Legal a b c d x y i j k l) :
    entry a b c d x y i j k l =
      value .six (numerator .six a b c d x i j y k l) / 72 := by
  change (channels .six).supported (F .six) a b c d (x,i,j) (y,k,l) = _
  unfold VariableSlots.supported
  rw [ite_eq_left]
  · rfl
  · simpa [Rules.leftValid,Rules.rightValid,rules,VariableSlots.rules,channels,and_assoc,Legal] using h

def Equation (u : Gauge) (a b c d x y : Label) (i j k l : Fin 6) : Prop :=
  ∑ p, ∑ q, vertex u a b x i p * vertex u x c d j q * entry a b c d x y p q k l =
  ∑ p, ∑ q, entry a b c d x y i j p q * (vertex u b c y p k * vertex u a y d q l)

theorem fixes_of_legal {u : Gauge} (f : ∀ a b c d x y i j k l,
    Legal a b c d x y i j k l → Equation u a b c d x y i j k l) : Fixes u := by
  apply fixes_of_equation
  intro a b c d x y i j k l
  by_cases hi : i.val < rule .six a b x
  · by_cases hj : j.val < rule .six x c d
    · by_cases hk : k.val < rule .six b c y
      · by_cases hl : l.val < rule .six a y d
        · exact f _ _ _ _ _ _ _ _ _ _ ⟨hi,hj,hk,hl⟩
        · have z p q r : entry a b c d x y p q r l = 0 :=
            Classical.byContradiction fun w => hl (support w).2.2.2
          simp [vertex_inactive_col (u := u) (a := a) (b := y) _ _ (le_of_not_gt hl),z]
      · have z p q r : entry a b c d x y p q k r = 0 :=
          Classical.byContradiction fun w => hk (support w).2.2.1
        simp [vertex_inactive_col (u := u) (a := b) (b := c) _ _ (le_of_not_gt hk),z]
    · have z p q r : entry a b c d x y p j q r = 0 :=
        Classical.byContradiction fun w => hj (support w).2.1
      simp [vertex_inactive (u := u) (a := x) (b := c) _ _ (le_of_not_gt hj),z]
  · have z p q r : entry a b c d x y i p q r = 0 :=
      Classical.byContradiction fun w => hi (support w).1
    simp [vertex_inactive (u := u) (a := a) (b := b) _ _ (le_of_not_gt hi),z]

end CatLib.IzumiXu.Action
