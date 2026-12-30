/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:24:29 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks
public import CatLib.Models.NearGroupFour.Channels
public import CatLib.FusionCategory.FusionMultiplicity.VariableNumbering

/-! # Near-group coordinates on the two rows of order four -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- The additive group indexing the invertible simples. -/
abbrev Lines : Shape → Type
  | .cyclic => Fin 4
  | .klein => Fin 2 × Fin 2

instance linesGroup (s : Shape) : AddCommGroup (Lines s) := by
  cases s
  · exact inferInstanceAs (AddCommGroup (Fin 2 × Fin 2))
  · exact inferInstanceAs (AddCommGroup (Fin 4))

instance linesFintype (s : Shape) : Fintype (Lines s) := by
  cases s
  · exact inferInstanceAs (Fintype (Fin 2 × Fin 2))
  · exact inferInstanceAs (Fintype (Fin 4))

instance linesDecidableEq (s : Shape) : DecidableEq (Lines s) := by
  cases s
  · exact inferInstanceAs (DecidableEq (Fin 2 × Fin 2))
  · exact inferInstanceAs (DecidableEq (Fin 4))

/-- Encode the two binary coordinates in increasing order of significance. -/
def slots : (s : Shape) → Lines s ≃ Fin 4
  | .cyclic => Equiv.refl _
  | .klein => {
    toFun := fun a => ⟨a.1.val+2*a.2.val, by omega⟩
    invFun := fun i => (⟨i.val%2, by omega⟩, ⟨i.val/2, by omega⟩)
    left_inv := by decide
    right_inv := by decide }

variable (s : Shape)

abbrev Solution := (rules s).Recoupling ℂ

def shape : NearGroup (rules s) (Lines s) where
  line g := (slots s g).castSucc
  star := 4
  zero := by cases s <;> rfl
  inj := (Fin.castSucc_injective _).comp (slots s).injective
  ne := by cases s <;> decide +kernel
  cover := by cases s <;> decide +kernel
  gg := by cases s <;> decide +kernel
  gx := by cases s <;> decide +kernel
  xg := by cases s <;> decide +kernel
  xxg := by cases s <;> decide +kernel
  xxx := by cases s <;> decide +kernel

theorem solution_table (R : Solution s) :
    categoryTable ℂ (R.numbering (Equiv.refl Label)) = RankFive.table (row s) :=
  (channels s).categoryTable_of_multiplicity R (Equiv.refl Label) (catalog s)

end CatLib.NearGroupFour
