/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:26:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularArithmetic

/-! # Polynomial functions of a tensor and a change of basis

Regularity is recorded for each coefficient in the tensor variables, all
with the same denominator. A single lift of an orbit relation controls
every positive power, with the exponent multiplied by that power.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Finset MvPolynomial
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I ι : Type*} [Fintype I] {K : Type*} [Field K] {d : I → ℕ}
    {w : AbsoluteValue K ℝ≥0} {n m : ℕ}

abbrev OrbitPoly (d : I → ℕ) (ι K : Type*) [Field K] :=
  MvPolynomial ι (GroupTuple d K → K)

def evaluate (g : GroupTuple d K) (y : ι → K) : OrbitPoly d ι K →+* K :=
  eval₂Hom (Pi.evalRingHom (fun _ => K) g) y

def CoeffRegular (w : AbsoluteValue K ℝ≥0) (n : ℕ) (P : OrbitPoly d ι K) : Prop :=
  ∀ a, Regular w n (P.coeff a)

variable [CharZero K]

namespace CoeffRegular
variable {P Q : OrbitPoly d ι K}

theorem mul (hP : CoeffRegular w n P) (hQ : CoeffRegular w m Q) (hw : IsNonarchimedean w) :
    CoeffRegular w (n+m) (P * Q) := by
  intro a
  rw [coeff_mul]
  exact Regular.sum hw fun t _ => (hP t.1).mul (hQ t.2) hw

theorem pow (hP : CoeffRegular w n P) (hw : IsNonarchimedean w) (r : ℕ) :
    CoeffRegular w (r*n) (P ^ r) := by
  induction r with
  | zero =>
    intro a
    rw [pow_zero, coeff_one]
    split
    · exact Regular.one hw _
    · exact Regular.zero hw _
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP hw

end CoeffRegular

def Lifts (w : AbsoluteValue K ℝ≥0) (F : GroupTuple d K → (ι → K) → K) : Prop :=
  ∃ n : ℕ, ∃ P : OrbitPoly d ι K, CoeffRegular w n P ∧
    ∀ g y, evaluate g y P = F g y

namespace Lifts

variable {F H : GroupTuple d K → (ι → K) → K}

theorem add (hf : Lifts w F) (hh : Lifts w H) (hw : IsNonarchimedean w) :
    Lifts w (fun g y => F g y + H g y) := by
  obtain ⟨r, P, hp, ep⟩ := hf
  obtain ⟨s, Q, hq, eq⟩ := hh
  refine ⟨max r s, P + Q, fun a => ?_, fun g y => by rw [map_add, ep, eq]⟩
  exact ((hp a).mono hw (le_max_left _ _)).add ((hq a).mono hw (le_max_right _ _))

theorem mul (hf : Lifts w F) (hh : Lifts w H) (hw : IsNonarchimedean w) :
    Lifts w (fun g y => F g y * H g y) := by
  obtain ⟨r, P, hp, ep⟩ := hf
  obtain ⟨s, Q, hq, eq⟩ := hh
  exact ⟨r+s, P * Q, hp.mul hq hw, fun g y => by rw [map_mul, ep, eq]⟩

theorem pow (hf : Lifts w F) (hw : IsNonarchimedean w) (r : ℕ) :
    Lifts w (fun g y => (F g y) ^ r) := by
  obtain ⟨s, P, hp, ep⟩ := hf
  exact ⟨r*s, P ^ r, hp.pow hw r, fun g y => by rw [map_pow, ep]⟩

theorem coeff (hw : IsNonarchimedean w) {f : GroupTuple d K → K} (hf : Regular w n f) :
    Lifts w (fun g (_ : ι → K) => f g) := by
  refine ⟨n, C f, fun a => ?_, fun g y => eval₂Hom_C _ _ _⟩
  rw [C_apply, coeff_monomial]
  split
  · exact hf
  · exact Regular.zero hw _

theorem var (hw : IsNonarchimedean w) (i : ι) :
    Lifts (d := d) w (fun _ (y : ι → K) => y i) := by
  refine ⟨0, X i, fun a => ?_, fun g y => eval₂Hom_X' _ _ _⟩
  rw [X, coeff_monomial]
  split
  · exact Regular.one hw _
  · exact Regular.zero hw _

theorem sum {J : Type*} {s : Finset J} (hw : IsNonarchimedean w)
    (f : J → GroupTuple d K → (ι → K) → K) (h : ∀ i ∈ s, Lifts w (f i)) :
    Lifts w (fun g y => ∑ i ∈ s, f i g y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact coeff hw (Regular.zero hw 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj))) hw

theorem prod {J : Type*} {s : Finset J} (hw : IsNonarchimedean w)
    (f : J → GroupTuple d K → (ι → K) → K) (h : ∀ i ∈ s, Lifts w (f i)) :
    Lifts w (fun g y => ∏ i ∈ s, f i g y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact coeff hw (Regular.one hw 0)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj))) hw

theorem polynomial (hw : IsNonarchimedean w)
    {act : GroupTuple d K → (ι → K) → (ι → K)}
    (ha : ∀ i : ι, Lifts w (fun g y => act g y i))
    {f : MvPolynomial ι K} (hf : IntegralCoeffs w f) :
    Lifts w (fun g y => eval (act g y) f) := by
  conv => arg 2; ext g y; rw [as_sum f, map_sum]
  apply sum (s := f.support) hw (fun a g y => eval (act g y) (monomial a (f.coeff a)))
  intro a _
  simp only [eval_monomial, Finsupp.prod]
  refine (coeff hw (Regular.const hw 0 (hf a))).mul ?_ hw
  exact prod (s := a.support) hw (fun i g y => act g y i ^ a i) fun i _ => (ha i).pow hw _

end Lifts

end CatLib.Frobenius.Reynolds
