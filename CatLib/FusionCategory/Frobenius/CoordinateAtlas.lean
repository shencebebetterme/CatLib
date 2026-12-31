/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:17:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoordinateMaps
public import CatLib.FusionCategory.Frobenius.FormalCharts

/-! # Gluing lifted coordinate systems on a projective atlas -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S T : Subring K} {x y : R} {m n : ℕ}
variable {J I : Type} [Fintype J] {z : J → R} {Z : I → J → Rˣ} {f : I → Rˣ}
    {U : I → Subring K} {V : I → I → Subring K}

theorem restrict (red : Reduction p r) (c : Coordinates p (r ∘ z) S)
    (L : Levels p r T) (h : S ≤ T) (m : ∀ j, z j ∈ L.regular) :
    (levels red c).regular ≤ L.regular :=
  fun _ b => L.all_iff.mpr fun n => layer_le L h m n ((levels red c).all_iff.mp b n)

theorem lifted (red : Reduction p r) (c : Coordinates p (r ∘ z) S) (j : J) :
    z j ∈ (levels red c).regular :=
  (levels red c).all_iff.mpr fun n => coord c.mem p n j

theorem Levels.unit_factor [IsDomain R] [CharZero R] (L : Levels p r S)
    (u : (m:K) ≠ 0) (a b : Rˣ)
    (g : b.val ∈ L.regular)
    (h : (a*b⁻¹).val ^ m ∈ L.regular)
    (res : r (a*b⁻¹).val ∈ S) (inv : (r (a*b⁻¹).val)⁻¹ ∈ S) :
    a.val ∈ L.regular := by
  have ma := L.unit_root u res inv ((a*b⁻¹).isUnit.map r).ne_zero h
  simpa only [← Units.val_mul,inv_mul_cancel_right] using L.regular.mul_mem ma g

def values (z : J → Rˣ) : J → R := fun j => (z j).val

/-- A choice of coordinates on each open. Across a pair of charts, a coordinate
on one is regular or has regular inverse on the other. -/
structure Frames (p : ℕ) [Fact p.Prime] [CharP K p] (r : R →+* K) (f : I → Rˣ)
    (U : I → Subring K) (V : I → I → Subring K) (Z : I → J → Rˣ) where
  red : Reduction p r
  chart : ∀ i, Coordinates p (r ∘ values (Z i)) (U i)
  cross : ∀ i j, Coordinates p (r ∘ values (Z i)) (V i j)
  left : ∀ i j, U i ≤ V i j
  right : ∀ i j, U j ≤ V i j
  ratio : ∀ i j, ((f i)⁻¹).val * (f j).val ∈ (levels red (chart i)).regular
  compare : ∀ i j t, (Z j t).val ∈ (levels red (chart i)).regular ∨
    ((Z j t)⁻¹).val ∈ (levels red (chart i)).regular

namespace Frames

variable (F : Frames p r f U V Z) [IsDomain R] [CharZero R]

theorem on_cross (i j : I) (t : J) :
    (Z j t).val ∈ (levels F.red (F.cross i j)).regular := by
  let L := levels F.red (F.cross i j)
  have h := restrict F.red (F.chart i) L (F.left i j) (lifted F.red (F.cross i j))
  rcases F.compare i j t with m|m
  · exact h m
  have inv : (r ((Z j t)⁻¹).val)⁻¹ = r (Z j t).val := by
    symm
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
  have g := L.invert (a := (Z j t)⁻¹) (h m) (by rw [inv]; exact F.right _ _ ((F.chart j).mem t))
  rwa [inv_inv] at g

def atlas : Atlas p r f U V where
  chart i := levels F.red (F.chart i)
  cross i j := levels F.red (F.cross i j)
  left i j n := layer_le _ (F.left i j) (lifted F.red (F.cross i j)) n
  right i j n := layer_le _ (F.right i j) (F.on_cross i j) n
  ratio := F.ratio

end Frames

end CatLib.Frobenius.External.Companion.Specialization
