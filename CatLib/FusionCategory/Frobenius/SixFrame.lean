/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:17:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullRows
public import CatLib.FusionCategory.Frobenius.GoldenEvaluation

/-! # Three lower labels coordinatize a six-label orbit -/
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


def lowerSet (a : I) (n : ℕ) (x : I) :=
  univ.filter fun i => i ∈ piece C n x ∧ M a i i = 0

structure Frame (h : FibonacciLoop a) (n : ℕ) (x i j r : I) : Prop where
  first : i ∈ piece C n x ∧ M a i i = 0
  second : j ∈ piece C n x ∧ M a j j = 0
  third : r ∈ piece C n x ∧ M a r r = 0
  ij : i ≠ j
  ir : i ≠ r
  jr : j ≠ r
  lower : lowerSet a n x = {i,j,r}

theorem split_sum (h : FibonacciLoop a) (n : ℕ) (x : I) {A : Type*} [AddCommMonoid A]
    (f : I → A) :
    ∑ z ∈ univ.filter (· ∈ piece C n x), f z =
      ∑ z ∈ lowerSet a n x, (f z + f (h.mate z)) := by
  rw [sum_add_distrib,← sum_filter_add_sum_filter_not (univ.filter (· ∈ piece C n x))
    (fun z => M a z z = 0) f,filter_filter]
  apply congrArg (_ + ·)
  symm
  apply sum_bij (fun z _ => h.mate z)
  · intro z hz
    obtain ⟨_,mem,lo⟩ := mem_filter.mp hz
    have hi := h.diagonals z
    rw [lo,zero_add] at hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.piece_mem mem⟩,hi.trans_ne one_ne_zero⟩
  · exact fun _ _ _ _ e => h.involutive.injective e
  · intro z hz
    obtain ⟨m,no⟩ := mem_filter.mp hz
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,h.piece_mem (mem_filter.mp m).2,
      (h.lower z).resolve_left no⟩,h.involutive z⟩
  exact fun _ _ => rfl

theorem lower_mem :
    i ∈ lowerSet a n x ↔ i ∈ piece C n x ∧ M a i i = 0 := by
  simp [lowerSet]

theorem choose_frame (h : FibonacciLoop a) (test : Test V l) (out : x ∉ V)
    (six : (univ.filter (· ∈ piece C n x)).card = 6) :
    ∃ i j r, Frame h n x i j r ∧ i ∉ V := by
  have card := split_sum h n x (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,six,show (1:ℕ)+1 = 2 from rfl] at card
  norm_num at card
  have size : (lowerSet a n x).card = 3 := by omega
  have mem := (piece_eq_iff (C := C) n x x).mp rfl
  obtain ⟨i,hi,no⟩ : ∃ i ∈ lowerSet a n x, i ∉ V := by
    rcases h.lower x with lo|lo
    · exact ⟨_,lower_mem.mpr ⟨mem,lo⟩,out⟩
    exact ⟨_,lower_mem.mpr ⟨h.piece_mem mem,lo⟩,h.missing test out⟩
  obtain ⟨j,r,ne,eq⟩ := card_eq_two.mp (show ((lowerSet a n x).erase i).card = 2 by
    rw [card_erase_of_mem hi,size])
  have hj := mem_erase.mp (show j ∈ (lowerSet a n x).erase i by rw [eq]; simp)
  have hr := mem_erase.mp (show r ∈ (lowerSet a n x).erase i by rw [eq]; simp)
  exact ⟨i,j,r,⟨lower_mem.mp hi,lower_mem.mp hj.2,lower_mem.mp hr.2,hj.1.symm,hr.1.symm,ne,
    by rw [← eq,insert_erase hi]⟩,no⟩

namespace Frame
variable (F : Frame h n x i j r)
include F

theorem sum {A : Type*} [AddCommMonoid A] (f : I → A) :
    ∑ z ∈ univ.filter (· ∈ piece C n x), f z =
    (f i + f (h.mate i)) + (f j + f (h.mate j)) + (f r + f (h.mate r)) := by
  rw [split_sum h,F.lower]
  simp [F.ij,F.ir,F.jr,add_assoc]

variable {R : Type} [CommRing R] {w : SimpleClass C → R}

theorem row (hw : Multiplicative w) (hb : b ∈ T n) (hy : y ∈ piece C n x) :
    w b * w y = Golden.ev (w a) (block h b y i) * w i +
      Golden.ev (w a) (block h b y j) * w j + Golden.ev (w a) (block h b y r) * w r := by
  rw [← hw b y]
  change ∑ z : I, (P b y z : R) * w z = _
  rw [← sum_subset (subset_univ (univ.filter (· ∈ piece C n x)))
    (f := fun z => (P b y z : R) * w z) (by
      intro z _ miss
      have zero : P b y z = 0 := by
        by_contra nz
        exact miss (mem_filter.mpr ⟨mem_univ _,product_inside hb hy nz⟩)
      rw [zero,Int.cast_zero,zero_mul]),F.sum]
  simp only [Golden.ev,block,Fibonacci_value h hw F.first.2,Fibonacci_value h hw F.second.2,
    Fibonacci_value h hw F.third.2,add_mul,mul_assoc]

theorem mass_eq (hw : Multiplicative w) :
    ∑ z ∈ univ.filter (· ∈ piece C n x), w z ^ 2 =
    (1+w a ^ 2) * (w i ^ 2 + w j ^ 2 + w r ^ 2) := by
  rw [F.sum,Fibonacci_value h hw F.first.2,Fibonacci_value h hw F.second.2,
    Fibonacci_value h hw F.third.2]
  ring

end Frame
end OrbitDegree
end CatLib.Frobenius.Tower
