/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:07:25 +08:00
-/
module

public import CatLib.Modular.WZW.ReducedWord
public import CatLib.Modular.WZW.HighestLine
public import CatLib.HopfAlgebra.Quantum.WeylProduct

/-! # Highest normalization of the ordered root factors

Each letter of a reduced expression contributes a positive root.
Conjugated raising divided powers of positive order therefore land
strictly above the highest line. The ordered product fixes tensors
with highest first factor, including for the chosen longest word.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open RootPairing QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType)
local notation "P" => t.rootPairing ℝ

/-- An actual root in integral Dynkin coordinates. -/
def rootDegree (r : (t.realisation ℝ).idx) (i : Fin t.rank) : ℤ :=
  (P).pairingIn ℤ r (t.simpleIndex ℝ i)

@[simp] theorem rootDegree_simple (i : Fin t.rank) :
    t.rootDegree (t.simpleIndex ℝ i) = t.cartan i :=
  funext fun j => t.pairing_simple ℝ i j

theorem rootDegree_pos {r : (t.realisation ℝ).idx} (hr : (t.base ℝ).IsPos r) :
    0 < t.height (t.rootDegree r) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have hs (j) (hj : j ∈ (t.base ℝ).support) : 0 < t.height (t.rootDegree j) := by
    obtain ⟨i,hi⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
    rw [← show (t.simpleIndex ℝ i).val = j from congrArg Subtype.val hi,
      t.rootDegree_simple, height_simple]
    have := t.d_pos i
    positivity
  refine hr.induction_on_add hs ?_
  intro i j l e h hj
  have he : t.rootDegree l = t.rootDegree i + t.rootDegree j :=
    funext fun _ => pairingIn_eq_add_of_root_eq_add e
  rw [he, map_add]
  exact add_pos h (hs j hj)

variable (k : ℕ)
local notation "D" => t.quantumDatum k

theorem rootDegree_reflect (i : Fin t.rank) (r : (t.realisation ℝ).idx) :
    reflectedDegree (D) i (t.rootDegree r) =
      t.rootDegree ((P).reflectionPerm (t.simpleIndex ℝ i) r) := by
  let j := (t.simpleIndex ℝ i).val
  have h : (P).root ((P).reflectionPerm j r) =
      (1 : ℤ) • (P).root r + (-(P).pairingIn ℤ r j) • (P).root j := by
    rw [one_smul, neg_smul, ← sub_eq_add_neg, root_reflectionPerm, reflection_apply_root' ℤ]
  ext b
  change t.rootDegree r b - t.rootDegree r i * t.cartan i b =
    (P).pairingIn ℤ ((P).reflectionPerm j r) (t.simpleIndex ℝ b)
  rw [pairingIn_eq_add_of_root_eq_smul_add_smul h, one_smul, smul_eq_mul, neg_mul,
    ← sub_eq_add_neg]
  unfold j
  rw [t.pairing_simple]
  rfl

theorem rootDegree_word (l : List (Fin t.rank)) (r : (t.realisation ℝ).idx) :
    Weyl.degree (D) l (t.rootDegree r) =
      t.rootDegree ((P).weylGroupToPerm (t.wordEval l) r) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [degree_cons, ih, rootDegree_reflect, wordEval_cons, map_mul, Equiv.Perm.mul_apply]
    rfl

theorem degree_pos_displacement (l : List (Fin t.rank)) (i : Fin t.rank) (n : ℕ) :
    Weyl.degree (D) l (displacement (D) .pos i n) =
      n • t.rootDegree ((P).weylGroupToPerm (t.wordEval l) (t.simpleIndex ℝ i)) := by
  rw [← t.rootDegree_word k, rootDegree_simple]
  have h : displacement (D) .pos i n = n • t.cartan i := by
    ext j
    simp [displacement_pos]
  rw [h]
  generalize t.cartan i = a
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [degree_cons, degree_cons, ih]
    ext b
    simp only [reflectedDegree, Pi.smul_apply, nsmul_eq_mul]
    ring

variable {t} in
theorem IsReducedWord.height_pos {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) :
    0 < t.height (Weyl.degree (D) l (displacement (D) .pos i n)) := by
  rw [t.degree_pos_displacement, map_nsmul, nsmul_eq_mul]
  exact mul_pos (by exact_mod_cast hn) (t.rootDegree_pos h.next_pos)

end DynkinType

namespace Weight
section
variable {t : DynkinType} {k ℓ : ℕ} (a : Weight t ℓ)
  (fac : ∀ i, quantumFactorial ((t.quantumDatum k).param i) (a.val i) ≠ 0)
  {X Y : t.WeightModules k} {x : X.obj.V}
  (hx : GradedHighest a.val X x) (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "D" => t.quantumDatum k
include fac hx hX

/-- A conjugated raising operator at a positive root annihilates the highest vector. -/
theorem rootVector_killed_of_factorial {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) :
    X.obj.ρ (rootVector (D) l .pos i n) x = 0 := by
  let b := a.degree + Weyl.degree (D) l (displacement (D) .pos i n)
  have hb : t.height a.degree < t.height b := by
    unfold b
    rw [map_add]
    exact lt_add_of_pos_right _ (h.height_pos k hn)
  obtain ⟨f,hf,e⟩ := hx.toBoundedHighest.negative_action (D) a.val fac (rootVector (D) l .pos i n)
  have he := a.proj_negative hx hf b hb.le
  rw [e, ite_eq_right (fun hh => hb.ne (congrArg t.height hh)), smul_zero] at he
  exact (rootVector_shift hX l .pos i n hx.proj).symm.trans he

theorem rootFactor_highest_of_factorial {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) (y : Y.obj.V) :
    rootFactor X Y hX hY l i (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y := by
  rw [rootFactor_tmul, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp only [← word_conj_dp hX, ← word_conj_dp hY, dp_zero, map_one,
      LinearEquiv.conj_apply_apply, Module.End.one_apply, LinearEquiv.apply_symm_apply,
      RootSeries.coefficient_zero, one_smul]
  · intro n _ hn
    rw [a.rootVector_killed_of_factorial fac hx hX h (Nat.pos_of_ne_zero hn), TensorProduct.zero_tmul, smul_zero]

theorem factorsFrom_highest_of_factorial (l m : List (Fin t.rank)) (h : t.IsReducedWord (l ++ m))
    (y : Y.obj.V) :
    factorsFrom X Y hX hY l m (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y := by
  induction m generalizing l with
  | nil => rfl
  | cons i m ih =>
    rw [factorsFrom, LinearEquiv.trans_apply, a.rootFactor_highest_of_factorial fac hx hX hY h]
    exact ih _ (by simpa)

theorem factors_highest_of_factorial {l : List (Fin t.rank)} (h : t.IsReducedWord l) (y : Y.obj.V) :
    factors X Y hX hY l (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y :=
  a.factorsFrom_highest_of_factorial fac hx hX hY [] l h y

theorem longestFactors_highest_of_factorial (y : Y.obj.V) :
    factors X Y hX hY t.longestWord (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y :=
  a.factors_highest_of_factorial fac hx hX hY t.longestWord_reduced y

end

variable {t : DynkinType} {k : ℕ} (a : Weight t k)
  {X Y : t.WeightModules k} {x : X.obj.V}
  (hx : GradedHighest a.val X x) (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "D" => t.quantumDatum k
include hx hX

theorem rootVector_killed {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) :
    X.obj.ρ (rootVector (D) l .pos i n) x = 0 :=
  a.rootVector_killed_of_factorial a.coord_factorial_ne_zero hx hX h hn

theorem rootFactor_highest {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) (y : Y.obj.V) :
    rootFactor X Y hX hY l i (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y :=
  a.rootFactor_highest_of_factorial a.coord_factorial_ne_zero hx hX hY h y

theorem factorsFrom_highest (l m : List (Fin t.rank)) (h : t.IsReducedWord (l ++ m))
    (y : Y.obj.V) :
    factorsFrom X Y hX hY l m (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y :=
  a.factorsFrom_highest_of_factorial a.coord_factorial_ne_zero hx hX hY l m h y

theorem factors_highest {l : List (Fin t.rank)} (h : t.IsReducedWord l) (y : Y.obj.V) :
    factors X Y hX hY l (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y :=
  a.factors_highest_of_factorial a.coord_factorial_ne_zero hx hX hY h y

theorem longestFactors_highest (y : Y.obj.V) :
    factors X Y hX hY t.longestWord (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y :=
  a.longestFactors_highest_of_factorial a.coord_factorial_ne_zero hx hX hY y

end Weight
end CatLib.WZW
