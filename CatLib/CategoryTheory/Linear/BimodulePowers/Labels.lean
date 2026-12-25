/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:32:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.AddVertex


/-! # Vertex labels on the free diagram recover ordered multiplication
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

/-- The coherent interval diagram of the n free bimodules. -/
abbrev test (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (n : ℕ) :=
  (tuples (Modules k R) n).functor.obj (sample k R n)

def single (r : Fin 1 → R →ₐ[k] S) : Coordinates (test k R 0) r where
  read {i j} _ := (r i).toLinearMap
  unit i _ := rfl
  mul {i j l} _ _ x y := by
    obtain rfl : i = j := by exact Fin.ext (by omega)
    obtain rfl : i = l := by exact Fin.ext (by omega)
    change r i (underlying (λ_ (𝟙_ 𝓑)).hom (pair (𝟙_ 𝓑) (𝟙_ 𝓑)
      (show R from x) (show R from y))) = _
    rw [pair_left, unit_left, map_mul]
    rfl
  reaches {i _} _ := ⟨(1 : R), map_one (r i)⟩

/-- Any list of vertex labels supplies multiplicative coordinates on
the free diagram, with no relations between their images. -/
def labels : {n : ℕ} → (r : Fin (n+1) → R →ₐ[k] S) → Coordinates (test k R n) r
  | 0, r => single r
  | _+1, r => (labels (fun i => r i.succ)).addVertex (r := r)

theorem labels_carrier (r : Fin (n+1) → R →ₐ[k] S) (p : power k R n) :
    (labels r).read (bot_le : ⊥ ≤ ⊤) (carrier k R n p) = contract r p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction p using tensor_induction with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | pure a p =>
      rw [contract_join, ← ih, carrier_join]
      exact initial_first (word (sample k R n)) (r 0)
        ((labels (fun i => r i.succ)).read (bot_le : ⊥ ≤ ⊤)) a (carrier k R n p)

variable (k R n)

/-- Put each label in its own factor. -/
def standard : Coordinates (test k R n) (slot k R) := labels (slot k R)

theorem standard_total (p : power k R n) :
    (standard k R n).read (bot_le : ⊥ ≤ ⊤) (carrier k R n p) = p :=
  (labels_carrier (slot k R) p).trans (contract_id p)

theorem standard_read (x : (word (sample k R n)).X) :
    (standard k R n).read (bot_le : ⊥ ≤ ⊤) x = (carrier k R n).symm x := by
  obtain ⟨p,rfl⟩ := (carrier k R n).surjective x
  rw [standard_total, LinearEquiv.symm_apply_apply]

end CatLib.BimodulePowers
