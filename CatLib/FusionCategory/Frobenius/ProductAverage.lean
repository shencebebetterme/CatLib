/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:24:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MatrixAverage

/-! # Iterating averages across the colors of a mixed tensor

The product functional is characterized here only on separated functions.
Those suffice for all coordinates of the action and their polynomial
combinations. Each factor uses a common determinant exponent.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Finset MvPolynomial Cayley
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {K : Type*} [Field K]

theorem product_functional {E : I → Type*} [∀ i, One (E i)]
    (A : ∀ i, (E i → K) →ₗ[K] K) (s : Finset I) :
    ∃ L : ((∀ i, E i) → K) →ₗ[K] K,
      ∀ f : ∀ i, E i → K, L (fun g => ∏ i ∈ s, f i (g i)) = ∏ i ∈ s, A i (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.proj 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, hL⟩ := ih
    let T : ((∀ i, E i) → K) →ₗ[K] ((∀ i, E i) → K) :=
      { toFun := fun h g => A i (fun x => h (Function.update g i x))
        map_add' := fun h k => funext fun g => (A i).map_add
          (fun x => h (Function.update g i x)) (fun x => k (Function.update g i x))
        map_smul' := fun t h => funext fun g => (A i).map_smul t
          (fun x => h (Function.update g i x)) }
    refine ⟨L.comp T, fun f => ?_⟩
    have ht : T (fun g => ∏ j ∈ insert i s, f j (g j)) =
        A i (f i) • (fun g => ∏ j ∈ s, f j (g j)) := by
      funext g
      change A i (fun x => ∏ j ∈ insert i s, f j (Function.update g i x j)) =
        A i (f i) * ∏ j ∈ s, f j (g j)
      rw [mul_comm, ← smul_eq_mul, ← map_smul]
      congr 1
      funext x
      rw [prod_insert hi, Function.update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [LinearMap.comp_apply, ht, map_smul, hL, smul_eq_mul, prod_insert hi]

abbrev GroupTuple (d : I → ℕ) (K : Type*) [Field K] := ∀ i, GL (d i) K

variable [Fintype I] {d : I → ℕ} {n m : ℕ} {w : AbsoluteValue K ℝ≥0}

abbrev IntegralCoeffs {ι : Type*} (w : AbsoluteValue K ℝ≥0) (f : MvPolynomial ι K) :=
  ∀ a, w (f.coeff a) ≤ 1

def separated (n : ℕ) (F : ∀ i, Poly (Fin (d i)) K) (g : GroupTuple d K) :=
  ∏ i, fraction (d i) n (F i) (g i)

/-- Finite sums of products of integral matrix polynomials divided by the
`n`th power of the product of determinants. -/
inductive Regular (w : AbsoluteValue K ℝ≥0) (n : ℕ) : (GroupTuple d K → K) → Prop
  | pure (c : K) (hc : w c ≤ 1) (F : ∀ i, Poly (Fin (d i)) K)
      (hf : ∀ i, IntegralCoeffs w (F i)) : Regular w n (c • separated n F)
  | add {f g} : Regular w n f → Regular w n g → Regular w n (f + g)

variable [CharZero K]

def integrate (d : I → ℕ) (n : ℕ) : (GroupTuple d K → K) →ₗ[K] K :=
  (product_functional (fun i => avg (K := K) (d i) n) univ).choose

omit [CharZero K] in
theorem integrate_prod (f : ∀ i, GL (d i) K → K) :
    integrate d n (fun g => ∏ i, f i (g i)) = ∏ i, avg (d i) n (f i) :=
  (product_functional (fun i => avg (K := K) (d i) n) univ).choose_spec f

theorem integrate_const (c : K) : integrate d n (fun _ => c) = c := by
  have he : integrate (K := K) d n 1 = 1 := by
    simpa [avg_one] using! integrate_prod (d := d) (n := n) (fun i => (1 : GL (d i) K → K))
  rw [show (fun _ : GroupTuple d K => c) = c • (1 : GroupTuple d K → K) by ext; simp,
    map_smul, he, smul_eq_mul, mul_one]

theorem integrate_separated (F : ∀ i, Poly (Fin (d i)) K) :
    integrate d n (separated n F) = ∏ i, average (d i) n (F i) := by
  unfold separated
  rw [integrate_prod (fun i => fraction (d i) n (F i))]
  simp [avg_fraction]

theorem translate {f : GroupTuple d K → K} (hf : Regular w n f) (g : GroupTuple d K) :
    integrate d n (fun h => f (h * g)) = integrate d n f := by
  induction hf with
  | add ha hb ia ib =>
    simp only [Pi.add_apply, map_add, ← Pi.add_def]
    rw [ia, ib]
  | pure c _ F _ =>
    change integrate d n (c • (fun h => separated n F (h * g))) = _
    rw [map_smul, map_smul]
    congr 1
    exact (integrate_prod (n := n) (d := d)
      (fun i h => fraction (d i) n (F i) (h * g i))).trans <|
      (prod_congr rfl (fun i _ => avg_translate (g i) (F i))).trans
        (integrate_prod (n := n) (d := d) (fun i => fraction (d i) n (F i))).symm

def cost (d : I → ℕ) := ∑ i, (d i * d i + d i)

theorem integrate_bound (hw : IsNonarchimedean w) {p B : ℕ} (hp : p.Prime) (hwp : w p < 1)
    (h : ∀ i, d i+n ≤ B) (h' : ∀ i, d i*n ≤ B)
    {f : GroupTuple d K → K} (hf : Regular w n f) :
    w ((p : K) ^ (cost d * Nat.log p B) * integrate d n f) ≤ 1 := by
  induction hf with
  | add _ _ ia ib =>
    rw [map_add, mul_add]
    exact (hw _ _).trans (max_le ia ib)
  | pure c hc F hF =>
    rw [map_smul, integrate_separated, smul_eq_mul, mul_left_comm, map_mul]
    apply mul_le_one' hc
    rw [cost, sum_mul, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, map_prod]
    exact prod_le_one (fun i _ => average_bound hw hp hwp (h i) (h' i) (hF i))

end CatLib.Frobenius.Reynolds
