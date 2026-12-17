/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:30:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalArtin
public import CatLib.FusionCategory.Frobenius.DiskSlice

/-! # The product relation in the colored sphere quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n m l j : ℕ}

open Sphere ColoredBraid

/-- Build the expression from twists, taking products only when the
two factors commute in the braid group. -/
inductive TwistProduct : GroupOn n → Prop
  | disk {g} (h : DiskTwist g) : TwistProduct g
  | inv {g} (h : TwistProduct g) : TwistProduct g⁻¹
  | mul {g k} (h : TwistProduct g) (e : TwistProduct k) (c : Commute g k) : TwistProduct (g*k)

namespace TwistProduct
variable {g : GroupOn n}

theorem conjugate (h : TwistProduct g) (a : GroupOn n) : TwistProduct (a*g*a⁻¹) := by
  change TwistProduct (MulAut.conj a g)
  induction h with
  | disk h => exact .disk (h.conjugate a)
  | inv _ ih => rw [map_inv]; exact .inv ih
  | mul _ _ c ih jh => rw [map_mul]; exact .mul ih jh (c.map _)

theorem pure (h : TwistProduct g) : endpointPerm n g = 1 := by
  induction h with
  | disk h => exact h.pure
  | inv _ ih => rw [map_inv,ih,inv_one]
  | mul _ _ _ ih jh => rw [map_mul,ih,jh,one_mul]

theorem closed (n : ℕ) : Intervals.Closed (TwistProduct (n := n)) :=
  ⟨fun h => .inv h,fun h k c => .mul h k c,fun h => h.conjugate⟩

variable {I : Type*} {w : Fin n → I} {z : Fin m → I}

def colored (h : TwistProduct g) (w : Fin n → I) : stabilizer w :=
  ⟨g,show w ∘ endpointPerm n g = w by rw [h.pure]; rfl⟩

theorem period (h : TwistProduct g) (r : ℕ) (w : Fin n → I) :
    projection r (stabilizer w) (h.colored w) ^ r = 1 := by
  induction h with
  | disk h => exact projection_period _ _ _ h
  | inv h ih =>
    change projection r (stabilizer w) (h.colored w)⁻¹ ^ r = 1
    rw [map_inv,inv_pow,ih,inv_one]
  | mul h k c ih jh =>
    have e : Commute (h.colored w) (k.colored w) := Subtype.ext c.eq
    change projection r (stabilizer w) (h.colored w * k.colored w) ^ r = 1
    rw [map_mul,(e.map _).mul_pow,ih,jh,one_mul]

end TwistProduct

theorem pair_product (n m l j : ℕ) :
    TwistProduct (loopZero n m l j * loopOne n m l j) := by
  rw [zero_interval,one_interval]
  exact Intervals.overlap (strand_artin _) (TwistProduct.closed _)
    (fun i k h => .disk (interval_twist _ i k h)) j l m n (by omega)

variable {I : Type*} {K : Type} {k : ℕ}
    {w : Fin n → I} {z : Fin m → I}

theorem Order.product (o : Order w z) (g : stabilizer z) (h : TwistProduct g.val) :
    TwistProduct (o.pull g).val := by
  cases o with
  | braid _ b _ => exact h.conjugate b⁻¹

variable (r : ℕ) (τ : K ≃ I)
    (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e))

local notation "π" => projection r (stabilizer w)

theorem product_period :
    toColored r τ a b d e o (atZero a b d e * atOne a b d e) ^ r = 1 := by
  let g := relabelBraid τ _ (atZero a b d e * atOne a b d e)
  exact (o.product g (pair_product m l j k)).period r w

/-- The actual endpoint homomorphism, without any group-theoretic hypothesis. -/
theorem unique_slice :
    ∃! f : Ordered r 4 →* Colored r w, Endpoints τ a b d e o π f :=
  (unique_slice_iff r τ a b d e o).mpr (product_period r τ a b d e o)

def slice : Ordered r 4 →* Colored r w := (unique_slice r τ a b d e o).exists.choose

theorem slice_endpoints :
    Endpoints τ a b d e o π (slice r τ a b d e o) :=
  (unique_slice r τ a b d e o).exists.choose_spec

end CatLib.Frobenius.Disk
