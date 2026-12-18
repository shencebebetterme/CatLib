/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:37:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciAction
public import CatLib.FusionCategory.Frobenius.SurvivorRank
public import CatLib.FusionCategory.Frobenius.OrbitCompression

/-! # The Fibonacci partner involution preserves all stages and the prime support -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Tower IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
variable {t : ℂ} {x y : SimpleClass C}
open Finset
local notation "M" => simpleFusionMatrix ℂ
variable {a : SimpleClass C}
open PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}

theorem FibonacciLoop.unique (h : FibonacciLoop a) (x : I) :
    ∃ y : I, y ≠ x ∧ M a y x = 1 ∧ ∀ j : I, j ≠ x → j ≠ y → M a j x = 0 := by
  have e := h.column x
  obtain ⟨y,hy,ny⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  refine ⟨y,(mem_erase.mp hy).1,?_⟩
  rw [← add_sum_erase _ _ hy] at e
  have nn : 0 ≤ ∑ j ∈ (univ.erase x).erase y, (M a j x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have pos : 0 ≤ M a y x := Int.natCast_nonneg (N a.rep x.rep y.rep)
  have eq : M a y x = 1 := by
    have nz : M a y x ≠ 0 := fun z => ny (by rw [z]; norm_num)
    have lt : M a y x < 2 := by by_contra! high; nlinarith
    omega
  refine ⟨eq,fun j jx jy => ?_⟩
  have bd := single_le_sum (f := fun i => (M a i x)^2) (fun _ _ => sq_nonneg _)
    (mem_erase.mpr ⟨jy,mem_erase.mpr ⟨jx,mem_univ j⟩⟩)
  nlinarith [sq_nonneg (M a j x)]

def FibonacciLoop.mate (h : FibonacciLoop a) (x : I) := (h.unique x).choose

theorem FibonacciLoop.ne (h : FibonacciLoop a) (x : I) : h.mate x ≠ x :=
  (h.unique x).choose_spec.1

theorem FibonacciLoop.edge (h : FibonacciLoop a) (x : I) : M a (h.mate x) x = 1 :=
  (h.unique x).choose_spec.2.1

theorem FibonacciLoop.involutive (h : FibonacciLoop a) : Function.Involutive h.mate := by
  intro x
  by_contra ne
  have zero := (h.unique (h.mate x)).choose_spec.2.2 x (h.ne x).symm (Ne.symm ne)
  have sym := simpleFusionMatrix_dual ℂ a
  rw [h.dual] at sym
  have eq : M a x (h.mate x) = M a (h.mate x) x :=
    congrArg (fun A : Matrix I I ℤ => A x (h.mate x)) sym
  rw [zero,h.edge] at eq
  exact zero_ne_one eq

theorem FibonacciLoop.piece_mem (h : FibonacciLoop a) {n : ℕ} (mem : y ∈ piece C n x) :
    h.mate y ∈ piece C n x := by
  apply PrimeOrbit.piece_mul (h.stage n) mem
  exact Nat.cast_ne_zero.mp ((h.edge y).trans_ne one_ne_zero)

theorem FibonacciLoop.missing (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V) :
    h.mate x ∉ V := by
  intro hit
  have eq : product a x (h.mate x) = 1 := h.edge x
  have rel := (missing_product out a).isolate (y := h.mate x)
    (fun j hj ne => (h.unique x).choose_spec.2.2 j (fun e => out (e ▸ hj)) ne)
  rw [eq] at rel
  exact (Nat.prime_iff_prime_int.mp test.prime).not_dvd_one (test.singles _ hit _ rel)

theorem FibonacciLoop.support (h : FibonacciLoop a) (test : Test V l) (x : I) :
    h.mate x ∈ V ↔ x ∈ V := by
  constructor
  · exact fun hx => Classical.byContradiction fun no => h.missing test no hx
  intro hx
  by_contra no
  exact h.missing test no (by rw [h.involutive x]; exact hx)

theorem FibonacciLoop.closed_support (h : FibonacciLoop a) (closed : ¬ Crosses C V) (x : I) :
    h.mate x ∈ V ↔ x ∈ V := by
  have back (i : I) (mem : h.mate i ∈ V) : i ∈ V := by
    by_contra out
    apply closed
    apply crosses_of_one C (a := a) out mem
    · rw [coeff_eq]
      exact h.edge i
    intro j hj occ
    by_contra ne
    apply occ
    rw [coeff_eq]
    exact (h.unique i).choose_spec.2.2 j (fun e => out (e ▸ hj)) ne
  exact ⟨back x,fun hx => back _ (by rw [h.involutive x]; exact hx)⟩

theorem FibonacciLoop.even (h : FibonacciLoop a) (S : Finset I)
    (closed : ∀ i ∈ S, h.mate i ∈ S) : Even S.card := by
  let e := Fintype.equivFin I
  let w (i : I) := if e i < e (h.mate i) then (1 : ℕ) else 0
  have eq : ∑ i ∈ S, w (h.mate i) = ∑ i ∈ S, w i := by
    apply sum_bij (fun i _ => h.mate i)
    · exact closed
    · exact fun _ _ _ _ t => h.involutive.injective t
    · exact fun i hi => ⟨h.mate i,closed i hi,h.involutive i⟩
    exact fun _ _ => rfl
  refine ⟨∑ i ∈ S, w i,?_⟩
  conv_rhs => rhs; rw [← eq]
  rw [← sum_add_distrib]
  have total (i : I) : w i + w (h.mate i) = 1 := by
    have ne : e (h.mate i) ≠ e i := e.injective.ne (h.ne i)
    unfold w
    rw [h.involutive i]
    rcases ne.lt_or_gt with lt|gt
    · simp [lt,lt.asymm]
    simp [gt,gt.asymm]
  simp [total]

theorem FibonacciLoop.even_orbit (h : FibonacciLoop a) (n : ℕ) (x : I) :
    Even (univ.filter (· ∈ piece C n x)).card := by
  apply h.even
  exact fun _ hi => mem_filter.mpr ⟨mem_univ _,h.piece_mem (mem_filter.mp hi).2⟩

theorem FibonacciLoop.even_support (h : FibonacciLoop a) (test : Test V l) (n : ℕ) (x : I) :
    Even (survivors V n x).card := by
  apply h.even
  intro i hi
  obtain ⟨_,mem,hit⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,h.piece_mem mem,(h.support test i).mpr hit⟩

end CatLib.Frobenius.DeligneExchange
