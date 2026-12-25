/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:32:00 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.FreeInterval


/-! # Multiplicative coordinates after adjoining an initial vertex
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}
open CatLib.TensorNerve
variable {S : Type u} [Ring S] [Algebra k S] {m : ℕ}
local notation "𝓑" => Modules k R

namespace Coordinates

variable {X : Strings (Modules k R) n} {r : Fin (n+2) → R →ₐ[k] S}
variable (c : Coordinates X (fun i => r i.succ))
local notation "Y" => TensorNerve.cons (free k R) X

/-- Keep the coordinates on the tail and multiply by the first vertex
label on each nonempty initial segment. -/
def longer {i j : Fin (n+2)} (a : i ≤ j) : ((Y).edge a).X →ₗ[k] S := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (r 0).toLinearMap
  · rename_i j
    exact initial (X.edge (bot_le : ⊥ ≤ j)) (r 0) (c.read _)
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact c.read (Fin.succ_le_succ_iff.mp a)

theorem longer_reaches {i j : Fin (n+2)} (a : i ≤ j) :
    ∃ x, c.longer (r := r) a x = 1 := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact ⟨(1 : R), map_one (r 0)⟩
  · rename_i j
    obtain ⟨x,hx⟩ := c.reaches (bot_le : ⊥ ≤ j)
    refine ⟨first _ 1 x, ?_⟩
    exact (initial_first _ (r 0) (c.read _) 1 x).trans (by rw [hx, map_one, one_mul])
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact c.reaches (Fin.succ_le_succ_iff.mp a)

theorem longer_mul {i j l : Fin (n+2)} (a : i ≤ j) (b : j ≤ l)
    (x : ((Y).edge a).X) (y : ((Y).edge b).X) :
    c.longer (r := r) (a.trans b) (glue (Y) a b x y) =
      c.longer (r := r) a x * c.longer (r := r) b y := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · cases l using Fin.cases
    · change r 0 (underlying (λ_ (𝟙_ 𝓑)).hom (pair (𝟙_ 𝓑) (𝟙_ 𝓑)
        (show R from x) (show R from y))) = _
      rw [pair_left, unit_left, map_mul]
      rfl
    · rename_i l
      let M := X.edge (bot_le : ⊥ ≤ l)
      let g := c.read (bot_le : ⊥ ≤ l)
      change initial M (r 0) g (underlying (λ_ (free k R ⊗ M)).hom
        (pair (𝟙_ 𝓑) (free k R ⊗ M) (show R from x) y)) = _
      rw [pair_left]
      exact initial_left M (r 0) g _ _
  · cases l using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    · rename_i j l
      let u := (bot_le : ⊥ ≤ j)
      let v := Fin.succ_le_succ_iff.mp b
      exact initial_mul (r 0) (c.read u) (X.mul u v).hom (c.read v) (c.read _)
        (c.mul u v) x y
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · cases l using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    · exact c.mul (Fin.succ_le_succ_iff.mp a) (Fin.succ_le_succ_iff.mp b) x y

def addVertex : Coordinates (Y) r where
  read := c.longer (r := r)
  unit i u := by
    cases i using Fin.cases
    · rfl
    · exact c.unit _ u
  mul := c.longer_mul (r := r)
  reaches := c.longer_reaches (r := r)

end Coordinates

end CatLib.BimodulePowers
