/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:28:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortWeights
public import CatLib.HopfAlgebra.Quantum.WeightHighest
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest

/-! # Integral characters of Lusztig's Cartan part

At a root of unity, the torus eigenvalues alone can lose the integral
weight. We normalize the shifted toral binomials at the shift that moves
the weight coordinate to zero. Pascal recursion in both directions shows
that this agrees with prescribing all Gaussian coefficients at any
nonnegative shift of that coordinate.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k]

/-- Symmetry of Gaussian binomials, including at singular parameters. -/
theorem choose_symm (q : kˣ) {n r : ℕ} (h : r ≤ n) :
    quantumChoose q n (n-r) = quantumChoose q n r := by
  have e : gaussian 1 n (n-r) = gaussian 1 n r := by
    apply IsFractionRing.injective Coeff Frac
    rw [map_gaussian _ v generic_weight, map_gaussian _ v generic_weight]
    have hn := factorial_ne_zero (d := 1) (by decide) n
    have hr := quantumChoose_mul_factorials (v ^ 1) n r h
    have hs := quantumChoose_mul_factorials (v ^ 1) n (n-r) (Nat.sub_le n r)
    rw [Nat.sub_sub_self h, mul_comm (quantumFactorial _ (n-r))] at hs
    exact mul_right_cancel₀ (right_ne_zero_of_mul (hr.trans_ne hn)) (hs.trans hr.symm)
  simpa only [map_gaussian _ _ (eval_weight _), pow_one] using congrArg (eval q) e

/-- The reflected Pascal recurrence uses the torus ordering of `toralBinomial_step`. -/
theorem choose_step (q : kˣ) (n r : ℕ) :
    quantumChoose q (n+1) (r+1) =
      weight q (r+1) * quantumChoose q n (r+1) +
      weight q ((r : ℤ)-n) * quantumChoose q n r := by
  by_cases h : n ≤ r
  · by_cases e : n = r
    · subst r
      simp [quantumChoose_eq_zero q (Nat.lt_succ_self n)]
    simp [quantumChoose_eq_zero q (show n+1 < r+1 by omega),
      quantumChoose_eq_zero q (show n < r+1 by omega), quantumChoose_eq_zero q (show n < r by omega)]
  rw [← choose_symm q (show r+1 ≤ n+1 by omega), Nat.succ_sub_succ_eq_sub,
    show n-r = n-(r+1)+1 by omega, quantumChoose_succ,
    ← show n-r = n-(r+1)+1 by omega, choose_symm q (by omega : r ≤ n),
    choose_symm q (by omega : r+1 ≤ n)]
  rw [show -(((n-(r+1) : ℕ) : ℤ)+1) = (r : ℤ) - n by omega,
    show (n : ℤ) - ((n-(r+1) : ℕ) : ℤ) = r+1 by omega, add_comm]

namespace WeightModule
variable {D : Datum k ι} (X : WeightModule D)

/-- A homogeneous vector carrying the full integral character of the torus. -/
structure IntegralWeight (a : ι → ℤ) (x : X.obj.V) : Prop where
  proj : X.p.proj a x = x
  normalized (i : ι) (t : ℕ) : X.obj.ρ (toralBinomial D i (-a i) (t+1)) x = 0

variable {X} {a : ι → ℤ} {x : X.obj.V}

private theorem binomial_step (hx : X.p.proj a x = x) (i : ι) (c : ℤ)
    (n t : ℕ) (hn : a i + c = n)
    (ht : X.obj.ρ (toralBinomial D i c t) x = quantumChoose (D.param i) n t • x) :
    X.obj.ρ (toralBinomial D i (c+1) (t+1)) x =
        quantumChoose (D.param i) (n+1) (t+1) • x ↔
      X.obj.ρ (toralBinomial D i c (t+1)) x = quantumChoose (D.param i) n (t+1) • x := by
  rw [toralBinomial_step, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, map_mul, Module.End.mul_apply, ht, map_smul,
    (X.hasWeight_of_proj hx).torusInv_apply, smul_comm (quantumChoose _ _ _), smul_smul,
    smul_smul, ← weight_add, show (t : ℤ)-c + -a i = t-n by omega, choose_step,
    add_smul, add_left_inj, mul_smul]
  exact (smul_right_injective _ (show weight (D.param i) (t+1) ≠ 0 from Units.ne_zero _)).eq_iff

theorem binomial_iff_normalized (hx : X.p.proj a x = x) (i : ι) (c : ℤ)
    (n : ℕ) (hn : a i + c = n) :
    (∀ t, X.obj.ρ (toralBinomial D i c t) x = quantumChoose (D.param i) n t • x) ↔
      ∀ t, X.obj.ρ (toralBinomial D i (-a i) (t+1)) x = 0 := by
  induction n generalizing c with
  | zero =>
    rw [show c = -a i by omega]
    constructor
    · intro h t
      simpa only [quantumChoose_eq_zero _ (Nat.succ_pos _), zero_smul] using h (t+1)
    · intro h t
      cases t with
      | zero => simp
      | succ t => rw [h, quantumChoose_eq_zero _ (Nat.succ_pos _), zero_smul]
  | succ n ih =>
    have e : a i + (c-1) = n := by omega
    rw [← ih (c-1) e]
    have step := binomial_step hx i (c-1) n
    simp only [sub_add_cancel] at step
    constructor
    · intro h t
      induction t with
      | zero => simp
      | succ t ht => exact (step t e ht).mp (h (t+1))
    · intro h t
      cases t with
      | zero => simp
      | succ t => exact (step t e (h t)).mpr (h (t+1))

namespace IntegralWeight

theorem binomial (hx : X.IntegralWeight a x) (i : ι) (c : ℤ) (n t : ℕ) (hn : a i + c = n) :
    X.obj.ρ (toralBinomial D i c t) x = quantumChoose (D.param i) n t • x :=
  (binomial_iff_normalized hx.proj i c n hn).mpr (hx.normalized i) t

theorem zero (X : WeightModule D) (a : ι → ℤ) : X.IntegralWeight a 0 :=
  ⟨map_zero _, fun _ _ => map_zero _⟩

theorem add {y : X.obj.V} (hx : X.IntegralWeight a x) (hy : X.IntegralWeight a y) :
    X.IntegralWeight a (x+y) :=
  ⟨by rw [map_add, hx.proj, hy.proj],
    fun i t => by rw [map_add, hx.normalized, hy.normalized, add_zero]⟩

theorem smul (hx : X.IntegralWeight a x) (r : k) : X.IntegralWeight a (r • x) :=
  ⟨by rw [map_smul, hx.proj], fun i t => by rw [map_smul, hx.normalized, smul_zero]⟩

/-- Higher divided powers shift the full character by their root degree. -/
theorem shift (hx : X.IntegralWeight a x) (s : Half) (j : ι) (n : ℕ) :
    X.IntegralWeight (a + displacement D s j n) (X.obj.ρ (dp D s j n) x) := by
  refine ⟨X.proj_dp_of_proj hx.proj s j n, ?_⟩
  intro i t
  rw [← Module.End.mul_apply, ← map_mul, toralBinomial_mul_dp, map_mul, Module.End.mul_apply,
    Pi.add_apply, show -(a i + displacement D s j n i) + displacement D s j n i = -a i by abel,
    hx.normalized, map_zero]

private theorem project_diagonal (r : Specialized D) (f : (ι → ℤ) → k)
    (hr : ∀ j, X.obj.ρ r (X.p.basis j) = f (X.p.degree j) • X.p.basis j)
    (b : ι → ℤ) (y : X.obj.V) :
    X.p.proj b (X.obj.ρ r y) = f b • X.p.proj b y := by
  suffices e : X.p.proj b * X.obj.ρ r = f b • X.p.proj b from LinearMap.congr_fun e y
  apply X.p.basis.ext
  intro j
  rw [Module.End.mul_apply, hr, map_smul, LinearMap.smul_apply, WeightBasis.proj_basis]
  split
  · rw [‹X.p.degree j = b›]
  · rw [smul_zero, smul_zero]

/-- Every homogeneous component of the cyclic submodule has its integral character. -/
theorem orbit (hx : X.IntegralWeight a x) (r : Specialized D) (b : ι → ℤ) :
    X.IntegralWeight b (X.p.proj b (X.obj.ρ r x)) := by
  induction r using generator_induction D generalizing b with
  | one =>
    rw [map_one, Module.End.one_apply]
    have e := X.p.projectors.apply_of_mem (b := a) (x := x) ⟨x,hx.proj⟩ b
    change X.p.proj b x = _ at e
    rw [e]
    split
    · exact ‹a = b› ▸ hx
    · exact zero _ _
  | smul c r hr =>
    rw [map_smul, LinearMap.smul_apply, map_smul]
    exact (hr b).smul c
  | add r s hr hs =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact (hr b).add (hs b)
  | gen s i n r hr =>
    rw [map_mul, Module.End.mul_apply, proj_dp]
    simpa only [sub_add_cancel] using (hr (b - displacement D s i n)).shift s i n
  | tor i r hr =>
    rw [map_mul, Module.End.mul_apply, project_diagonal (X := X) _
      (fun c => weight (D.param i) (c i)) (fun j => X.p.toral j i)]
    exact (hr b).smul _
  | inv i r hr =>
    rw [map_mul, Module.End.mul_apply, project_diagonal (X := X) _
      (fun c => weight (D.param i) (-c i)) (fun j => (X.p.toral j).torusInv_apply i)]
    exact (hr b).smul _

end IntegralWeight

/-- The prescribed integral grading agrees with the full toral characters. -/
def HasIntegralWeights (X : WeightModule D) : Prop :=
  ∀ (a : ι → ℤ) (x : X.obj.V), X.p.proj a x = x → X.IntegralWeight a x

theorem IntegralWeight.generates [CategoryTheory.Simple X] (hx : X.IntegralWeight a x)
    (hne : x ≠ 0) : X.HasIntegralWeights := by
  intro b y hy
  obtain ⟨r,rfl⟩ := X.cyclic hx.proj hne y
  exact hy ▸ hx.orbit r b

end WeightModule

theorem GradedHighest.integralWeight {D : Datum k ι} {X : WeightModule D} {a : ι → ℕ} {x : X.obj.V}
    (hx : GradedHighest a X x) (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0) :
    X.IntegralWeight (fun i => (a i : ℤ)) x := by
  refine ⟨hx.proj, fun i => ?_⟩
  exact (WeightModule.binomial_iff_normalized hx.proj i 0 (a i) (by simp)).mp
    (hx.toBoundedHighest.binomial D a i (ha i))

theorem GradedHighest.hasIntegralWeights {D : Datum k ι} {X : WeightModule D}
    [CategoryTheory.Simple X] {a : ι → ℕ} {x : X.obj.V}
    (hx : GradedHighest a X x) (ha : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0) :
    X.HasIntegralWeights :=
  (hx.integralWeight ha).generates hx.ne_zero

end CatLib.QuantumGroup.Lusztig
