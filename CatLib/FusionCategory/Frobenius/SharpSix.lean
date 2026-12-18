/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:24:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SixPrime

/-! # Perron bounds on the three compressed rows of a six-label orbit -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open DeligneExchange
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ
open PrimeOrbit
variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l m : ℕ}
variable {i j r : SimpleClass C}
local notation "P" => product
variable {h : FibonacciLoop a}
namespace Frame
variable (F : Frame h n x i j r)

local notation "f" => Perron.f

theorem swap : Frame h n x i j r → Frame h n x j i r := fun H =>
  ⟨H.second,H.first,H.third,H.ij.symm,H.jr,H.ir,H.lower.trans (by ext; simp; tauto)⟩

theorem turn : Frame h n x i j r → Frame h n x j r i := fun H =>
  ⟨H.second,H.third,H.first,H.jr,H.ij.symm,H.ir.symm,H.lower.trans (by ext; simp; tauto)⟩

def count (h : FibonacciLoop a) (b i j : I) :=
  N b.rep i.rep j.rep + N b.rep i.rep (h.mate j).rep

theorem count_zero (e : count h b i j = 0) : block h b i j = (0,0) := by
  unfold count at e
  simp [block,product,(Nat.add_eq_zero_iff.mp e).1,(Nat.add_eq_zero_iff.mp e).2]

theorem count_le (h : FibonacciLoop a) (b i j : I) :
    (count h b i j : ℝ) ≤ Golden.ev (f a) (block h b i j) := by
  have one : 1 ≤ f a := by nlinarith [h.fp,Perron.pos a]
  simp only [count,Nat.cast_add,Golden.ev,block,product,Int.cast_natCast]
  exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _) one)

theorem perron : Multiplicative (C := C) Perron.f := by
  intro c y
  simpa only [value,LinearMap.coe_mk,AddHom.coe_mk,product,Int.cast_natCast,Perron.N]
    using Perron.row c y

include F in
theorem bound (hb : b ∈ T n) (small : f b ≤ 19/8) (hy : y ∈ piece C n x)
    {s t u : ℕ} (hi : s ≤ count h b y i) (hj : t ≤ count h b y j)
    (hr : u ≤ count h b y r) :
    (s : ℝ)*f i + t*f j + u*f r ≤ 19/8*f y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small (Perron.pos y).le)
  rw [F.row perron hb hy]
  have step (z : I) {m : ℕ} (le : m ≤ count h b y z) :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr le).trans (count_le h b y z)) (Perron.pos z).le
  exact add_le_add (add_le_add (step i hi) (step j hj)) (step r hr)

variable (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
  (hb : b ∈ (fusionBasedRingData (C := C) ℂ).upperCentralSeries n)
  (motion : DyadicMotion (IntrinsicSphericalization.simpleDimension C b ^ 2))
  (small : Perron.f b ≤ 19/8)

include hs full hb in
theorem reverse_count (h : FibonacciLoop a) (hi : i ∈ piece C n x ∧ M a i i = 0)
    (hj : j ∈ piece C n x ∧ M a j j = 0) : count h b i j = count h b j i := by
  have e := symmetric_block p hs h full hb hi.1 hi.2 hj.2
  simp only [block,product,Prod.mk.injEq,Nat.cast_inj] at e
  exact congrArg₂ Nat.add e.1 e.2

include F hs full hb motion

theorem contact : 1 ≤ count h b i j ∨ 1 ≤ count h b i r := by
  by_contra! no
  apply F.det_ne p hs full hb motion
  rw [det,count_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ no.1)),
    count_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ no.2))]
  simp [Golden.minor,Golden.mul]

theorem leaf : 1 ≤ count h b j j ∨ 1 ≤ count h b j r ∨ 1 ≤ count h b r r := by
  by_contra! no
  apply F.det_ne p hs full hb motion
  rw [det,count_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ no.1)),
    count_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ no.2.1)),
    count_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ no.2.2))]
  simp [Golden.minor,Golden.mul]


include small

theorem diagonal : Golden.Thin (block h b i i) := by
  apply Golden.thin_of_sum
  change count h b i i ≤ 1
  by_contra! hi
  rcases F.contact p hs full hb motion with ij|ir
  · have one := F.bound hb small F.first.1 hi ij (Nat.zero_le _)
    rw [reverse_count p hs full hb h F.first F.second] at ij
    have two := F.bound hb small F.second.1 ij (Nat.zero_le _) (Nat.zero_le _)
    norm_num at one two
    linarith only [one,two,Perron.pos i]
  have one := F.bound hb small F.first.1 hi (Nat.zero_le _) ir
  rw [reverse_count p hs full hb h F.first F.third] at ir
  have two := F.bound hb small F.third.1 ir (Nat.zero_le _) (Nat.zero_le _)
  norm_num at one two
  linarith only [one,two,Perron.pos i]

theorem no_star (ij : 2 ≤ count h b i j) (ir : 1 ≤ count h b i r) : False := by
  have one := F.bound hb small F.first.1 (Nat.zero_le _) ij ir
  rw [reverse_count p hs full hb h F.first F.second] at ij
  rw [reverse_count p hs full hb h F.first F.third] at ir
  have two := F.bound hb small F.second.1 ij (Nat.zero_le _) (Nat.zero_le _)
  have three := F.bound hb small F.third.1 ir (Nat.zero_le _) (Nat.zero_le _)
  norm_num at one two three
  rcases F.leaf p hs full hb motion with jj|jr|rr
  · have t := F.bound hb small F.second.1 ij jj (Nat.zero_le _)
    norm_num at t
    linarith only [one,t,three,Perron.pos i]
  · have t := F.bound hb small F.second.1 ij (Nat.zero_le _) jr
    norm_num at t
    linarith only [one,t,three,Perron.pos i]
  have t := F.bound hb small F.third.1 ir (Nat.zero_le _) rr
  norm_num at t
  linarith only [one,two,t,Perron.pos i]

theorem edge : Golden.Thin (block h b i j) := by
  apply Golden.thin_of_sum
  change count h b i j ≤ 1
  by_contra! ij
  rcases F.turn.turn.contact p hs full hb motion with ri|rj
  · rw [reverse_count p hs full hb h F.third F.first] at ri
    exact F.no_star p hs full hb motion small ij ri
  rw [reverse_count p hs full hb h F.third F.second] at rj
  rw [reverse_count p hs full hb h F.first F.second] at ij
  exact F.swap.no_star p hs full hb motion small ij rj

theorem clear_of_small : Golden.clears (F.det b) :=
  (Golden.thin_minor (F.edge p hs full hb motion small)
    (F.swap.turn.edge p hs full hb motion small) (F.turn.edge p hs full hb motion small)
    (F.turn.diagonal p hs full hb motion small) (F.turn.turn.diagonal p hs full hb motion small)
    ).resolve_left (F.det_ne p hs full hb motion)

end Frame
end OrbitDegree
end CatLib.Frobenius.Tower
