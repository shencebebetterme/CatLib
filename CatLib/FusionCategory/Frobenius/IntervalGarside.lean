/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:39:04 +08:00
-/
module

public import CatLib.BraidGroup.HalfTwist
public import CatLib.FusionCategory.Frobenius.IntervalTwists

/-! # Interval twists as Garside squares

The recursion by winds used for fusion trees agrees with squaring the
positive braid reversing the chosen interval. This holds in every Artin
family, so the comparison also applies directly to monodromy matrices.
-/

@[expose] public section
namespace CatLib.Frobenius.Disk.Intervals
open Garside

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

private theorem runs (s : ℕ → G) (i d : ℕ) :
    ascProd (fun j => s (i+j)) (d+1) = s i * ascProd (fun j => s (i+1+j)) d ∧
    descProd (fun j => s (i+j)) (d+1) = descProd (fun j => s (i+1+j)) d * s i := by
  induction d with
  | zero => simp [ascProd, descProd]
  | succ d ih =>
    constructor
    · rw [ascProd_succ, ih.1, ascProd_succ _ d, mul_assoc, Nat.add_right_comm i 1 d, Nat.add_assoc]
    · rw [descProd_succ, ih.2, descProd_succ _ d, mul_assoc, Nat.add_right_comm i 1 d, Nat.add_assoc]

private theorem wind_eq_runs (s : ℕ → G) (i d : ℕ) :
    ascProd (fun j => s (i+j)) d * descProd (fun j => s (i+j)) d = wind s i d := by
  induction d generalizing i with
  | zero => simp [ascProd, descProd, wind]
  | succ d ih =>
    rw [(runs s i d).1, (runs s i d).2, wind, mul_assoc, ← mul_assoc _ _ (s i), ih, mul_assoc]

theorem twist_eq_square (H : Artin s N) (i d : ℕ) (h : i+d < N) :
    twist s i (d+1) = halfTwist (fun j => s (i+j)) d ^ 2 := by
  induction d generalizing i with
  | zero => simp [twist, wind, halfTwist]
  | succ d ih =>
    let a : ℕ → G := fun j => s (i+j)
    have ha : ArtinFamily a (d+1) := {
      comm := fun u v huv hv => (H.far (i+u) (i+v) (by omega) (by omega)).eq
      braid := fun u hu => H.near (i+u) (by omega)
    }
    have slide : halfTwist a d * descProd a (d+1) =
        descProd a (d+1) * halfTwist (fun j => s (i+1+j)) d := by
      rw [← ha.descProd_mul_halfTwist_shift le_rfl le_rfl]
      simp only [a, Nat.add_right_comm i 1, Nat.add_assoc]
    have e : halfTwist a (d+1) ^ 2 =
        ascProd a (d+1) * descProd a (d+1) * halfTwist (fun j => s (i+1+j)) d ^ 2 := by
      rw [pow_two]
      nth_rw 1 [halfTwist_succ a d]
      rw [ha.halfTwist_succ_eq_mul_descProd le_rfl, slide, mul_assoc,
        ← mul_assoc (halfTwist a d), slide, pow_two, mul_assoc, mul_assoc]
    rw [twist, ← (wind_twist H i (d+1) (d+1) h le_rfl).eq, ih (i+1) (by omega)]
    exact (congrArg (· * halfTwist (fun j => s (i+1+j)) d ^ 2)
      (wind_eq_runs s i (d+1)).symm).trans e.symm

end CatLib.Frobenius.Disk.Intervals
