/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:09:15 +08:00
-/
module

public import CatLib.Modular.VafaEquations
import Mathlib.Tactic.LinearCombination

/-! # Summing the Anderson–Moore–Vafa equations against dimensions

The calculation works in rings with torsion, in particular in the ring of
integral dimensions modulo a common twist period. -/

@[expose] public section
namespace CatLib.Vafa
noncomputable section
open scoped BigOperators
variable {I R : Type*} [Fintype I] [CommRing R]

private def weight (d f : I → R) := ∑ i, d i * f i

private theorem weight_swap (d e : I → R) (f : I → I → R) :
    weight d (fun i => weight e (f i)) = weight e (fun j => weight d (fun i => f i j)) := by
  simp only [weight, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private theorem weight_add (d f g : I → R) :
    weight d (fun i => f i + g i) = weight d f + weight d g := by
  simp [weight, mul_add, Finset.sum_add_distrib]

private theorem weight_sum (d : I → R) (f : I → I → R) :
    weight d (fun i => ∑ j, f i j) = ∑ j, weight d (fun i => f i j) := by
  simp only [weight, Finset.mul_sum]
  exact Finset.sum_comm

private theorem weight_mul (d f : I → R) (r : R) :
    weight d (fun i => f i * r) = weight d f * r := by
  simp [weight, Finset.sum_mul, mul_assoc]

private def triple (n : I → I → I → R) (i j m r : I) := ∑ p, n i j p * n p m r

/-- Character-weighted Vafa equations. Use d on the outgoing leg and
its dual e on the two summed incoming legs. This permits nonreal
characters. The formal codegree is the pairing of d with e. -/
theorem character_weighted_vafa (n : I → I → I → R) (d e t : I → R)
    (sym : ∀ i j p, n i j p = n j i p)
    (dim : ∀ i j, (∑ r, d r * n i j r) = d i * d j)
    (dual : ∀ j r, (∑ i, e i * n i j r) = d j * e r)
    (vafa : ∀ i j m r,
      (∑ p, n i j p * n p m r) * (t i + t j + t m + t r) =
        ∑ p, (n i j p * n p m r + n i m p * n p j r + n j m p * n p i r) * t p) (m : I) :
    (∑ i, e i * d i) ^ 2 * d m * t m = 0 := by
  let D := weight e d
  let L := weight e (fun i => d i * t i)
  let S := triple n
  have out (i j : I) : weight d (S i j m) = d i * d j * d m := by
    change weight d (fun r => ∑ p, n i j p * n p m r) = _
    rw [weight_sum]
    simp_rw [mul_comm (n i j _) (n _ m _), weight_mul,
      show ∀ p, weight d (n p m) = d p * d m from fun p => dim p m]
    calc
      _ = (∑ p, d p * n i j p) * d m := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [dim]
  have inp (j r : I) : weight e (fun i => S i j m r) = d j * d m * e r := by
    change weight e (fun i => ∑ p, n i j p * n p m r) = _
    rw [weight_sum]
    simp_rw [weight_mul, show ∀ p, weight e (fun i => n i j p) = d j * e p from fun p => dual j p]
    calc
      _ = d j * (∑ p, e p * n p m r) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [dual]; ring
  have symS (i j r : I) : S i j m r = S j i m r := by simp only [S,triple,sym i j]
  let W (f : I → I → I → R) := weight e (fun i => weight e (fun j => weight d (f i j)))
  have pair (i : I) (a : R) : weight e (fun j => weight d (fun r => S i j m r * a)) =
      (d i*a)*(D*d m) := by
    have leaf (j : I) : weight d (fun r => S i j m r * a) = d j*(d i*a*d m) := by
      rw [weight_mul, out]; ring
    simp_rw [leaf]
    rw [weight_mul]
    change D * _ = _
    ring
  have WI : W (fun i j r => S i j m r * t i) = L * (D*d m) := by
    dsimp only [W]; simp_rw [pair]; exact weight_mul _ _ _
  have WJ : W (fun i j r => S i j m r * t j) = L * (D*d m) := by
    dsimp only [W]
    rw [weight_swap]
    simpa only [symS] using WI
  have WR : W (fun i j r => S i j m r * t r) = L * (D*d m) := by
    have leaf (j r : I) : weight e (fun i => S i j m r * t r) = d j * (e r*t r*d m) := by
      rw [weight_mul,inp]; ring
    have mid (r : I) : weight e (fun j => weight e (fun i => S i j m r * t r)) =
        (e r*t r)*(D*d m) := by
      simp_rw [leaf]; rw [weight_mul]; change D * _ = _; ring
    dsimp only [W]
    simp_rw [weight_swap e d (fun j r => S _ j m r * t r)]
    rw [weight_swap]
    simp_rw [weight_swap e e (fun i j => S i j m _ * t _), mid]
    rw [weight_mul]
    suffices weight d (fun r => e r * t r) = L by rw [this]
    simp only [L, weight, mul_left_comm]
  have WM : W (fun i j r => S i j m r * t m) = D^2 * d m * t m := by
    dsimp only [W]; simp_rw [pair]; rw [weight_mul,weight_mul]
    change D * t m * (D*d m) = _; ring
  have C₁ (p : I) : W (fun i j r => n i j p * n p m r * t p) = e p * (d p * t p) * (D*d m) := by
    have leaf (i j : I) : weight d (fun r => n i j p * n p m r * t p) =
        n j i p * (d p*d m*t p) := by
      simp_rw [show ∀ r, n i j p*n p m r*t p = n p m r*(n i j p*t p) by intros; ring]
      rw [weight_mul, show weight d (n p m) = _ from dim p m, sym i j]; ring
    have mid (i : I) : weight e (fun j => n j i p * (d p*d m*t p)) =
        d i * (e p*d p*d m*t p) := by
      rw [weight_mul, show weight e (fun j => n j i p) = _ from dual i p]; ring
    dsimp only [W]; simp_rw [leaf, mid]; rw [weight_mul]; change D * _ = _; ring
  have C₂ (p : I) : W (fun i j r => n i m p * n p j r * t p) = e p * (d p * t p) * (D*d m) := by
    have leaf (i j : I) : weight d (fun r => n i m p*n p j r*t p) =
        d j*(n i m p*(d p*t p)) := by
      simp_rw [show ∀ r, n i m p*n p j r*t p = n p j r*(n i m p*t p) by intros; ring]
      rw [weight_mul, show weight d (n p j) = _ from dim p j]; ring
    have mid (i : I) : weight e (fun j => d j*(n i m p*(d p*t p))) = n i m p*(D*d p*t p) := by
      rw [weight_mul]; change D * _ = _; ring
    dsimp only [W]; simp_rw [leaf,mid]
    rw [weight_mul, show weight e (fun i => n i m p) = _ from dual m p]; ring
  have C₃ (p : I) : W (fun i j r => n j m p * n p i r * t p) = e p * (d p * t p) * (D*d m) := by
    dsimp only [W]; rw [weight_swap]; exact C₂ p
  have eq := congrArg W (funext fun i => funext fun j => funext fun r => vafa i j m r)
  change W (fun i j r => S i j m r * _) = _ at eq
  simp only [mul_add, add_mul] at eq
  have add (f g : I → I → I → R) : W (fun i j r => f i j r + g i j r) = W f + W g := by
    dsimp only [W]; simp_rw [weight_add]
  have sum (f : I → I → I → I → R) : W (fun i j r => ∑ p, f p i j r) = ∑ p, W (f p) := by
    dsimp only [W]; simp_rw [weight_sum]
  rw [add, add, add, WI, WJ, WR, WM, sum] at eq
  simp_rw [add, C₁, C₂, C₃, ← add_mul, ← Finset.sum_mul] at eq
  simp only [add_mul, Finset.sum_add_distrib] at eq
  change _ = L*(D*d m)+L*(D*d m)+L*(D*d m) at eq
  have final : D^2*d m*t m = 0 := by linear_combination eq
  exact final

/-- The dimension-weighted Vafa equations imply `D² dₘ tₘ = 0`.
Here `t` denotes the additive twists and the two dimension equations
are tensor multiplicativity and Frobenius reciprocity. -/
theorem weighted_vafa (n : I → I → I → R) (d t : I → R)
    (sym : ∀ i j p, n i j p = n j i p)
    (dim : ∀ i j, (∑ r, d r * n i j r) = d i * d j)
    (dual : ∀ j r, (∑ i, d i * n i j r) = d j * d r)
    (vafa : ∀ i j m r,
      (∑ p, n i j p * n p m r) * (t i + t j + t m + t r) =
        ∑ p, (n i j p * n p m r + n i m p * n p j r + n j m p * n p i r) * t p) (m : I) :
    (∑ i, d i ^ 2) ^ 2 * d m * t m = 0 := by
  simpa only [pow_two] using character_weighted_vafa n d d t sym dim dual vafa m

end
end CatLib.Vafa
