/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:54:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightModule
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # One simple-root factor of the positive universal R-matrix

In the convention `Δ(Eᵢ) = Eᵢ ⊗ Kᵢ + 1 ⊗ Eᵢ`, we place the Cartan
factor on the left. Here we construct the factor belonging to one
simple root as an operator on the underlying tensor product. The divided
power expansion involves no division by quantum factorials. A uniform
bound on its positive-degree powers proves invertibility at specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory Module TensorProduct
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable {k ι : Type u} [Field k] {D : Datum k ι}
variable (X Y : WeightModule D) (i : ι)
local notation "V" => X.obj.V ⊗[k] Y.obj.V

namespace RootSeries

/-- Tensor of opposing divided powers at one node. -/
def term (n : ℕ) : Module.End k V :=
  TensorProduct.map (X.obj.ρ (dp D .pos i n)) (Y.obj.ρ (dp D .neg i n))

@[simp] theorem term_zero : term X Y i 0 = 1 := by
  simp [term]

theorem term_mul (m n : ℕ) :
    term X Y i m * term X Y i n =
      quantumChoose (D.param i) (m+n) m ^ 2 • term X Y i (m+n) := by
  rw [term, term, term, ← TensorProduct.map_mul, ← map_mul, ← map_mul,
    dp_mul, dp_mul, map_smul, map_smul, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, smul_smul, sq]

/-- An order past the smaller of the two weight bounds acts by zero. -/
def bound : ℕ :=
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
  let := Y.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k Y.obj.V)
  min (X.p.bound i) (Y.p.bound i)

theorem term_eq_zero {n : ℕ} (hn : bound X Y i < n) : term X Y i n = 0 := by
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
  let := Y.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k Y.obj.V)
  change min (X.p.bound i) (Y.p.bound i) < n at hn
  rcases min_lt_iff.mp hn with h|h
  · rw [term, X.p.vanishing .pos i n h, TensorProduct.map_zero_left]
  · rw [term, Y.p.vanishing .neg i n h, TensorProduct.map_zero_right]

variable (c : ℕ → k)

/-- Evaluate any series in opposing divided powers on two weight modules. -/
def series : Module.End k V :=
  ∑ n ∈ Finset.range (bound X Y i + 1), c n • term X Y i n

/-- Any larger truncation gives the same operator. -/
theorem series_eq {N : ℕ} (h : bound X Y i ≤ N) :
    series X Y i c = ∑ n ∈ Finset.range (N + 1), c n • term X Y i n := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro n _ hn
  rw [Finset.mem_range] at hn
  rw [term_eq_zero X Y i (show bound X Y i < n by omega), smul_zero]

theorem series_sub_one (hc : c 0 = 1) :
    series X Y i c - 1 =
      ∑ n ∈ Finset.range (bound X Y i), c (n+1) • term X Y i (n+1) := by
  rw [series, Finset.sum_range_succ', hc, term_zero, one_smul, add_sub_cancel_right]

private theorem pow_mul_eq_zero (hc : c 0 = 1) (m n : ℕ) (h : bound X Y i < m+n) :
    (series X Y i c - 1) ^ m * term X Y i n = 0 := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, one_mul, term_eq_zero X Y i (by omega)]
  | succ m ih =>
    rw [pow_succ, mul_assoc]
    nth_rw 2 [series_sub_one X Y i c hc]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro r _
    rw [smul_mul_assoc, term_mul, mul_smul_comm, mul_smul_comm, ih _ (by omega),
      smul_zero, smul_zero]

/-- A series with constant term one is unipotent, with an explicit exponent. -/
theorem unipotent (hc : c 0 = 1) :
    (series X Y i c - 1) ^ (bound X Y i + 1) = 0 := by
  simpa only [term_zero, mul_one] using
    pow_mul_eq_zero X Y i c hc (bound X Y i + 1) 0 (by omega)

theorem series_isUnit (hc : c 0 = 1) : IsUnit (series X Y i c) := by
  have h : IsNilpotent (series X Y i c - 1) := ⟨_, unipotent X Y i c hc⟩
  simpa only [sub_add_cancel] using h.isUnit_add_one

theorem series_tmul (x : X.obj.V) (y : Y.obj.V) :
    series X Y i c (x ⊗ₜ[k] y) =
      ∑ n ∈ Finset.range (bound X Y i + 1),
        c n • (X.obj.ρ (dp D .pos i n) x ⊗ₜ[k] Y.obj.ρ (dp D .neg i n) y) := by
  simp only [series, term, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]

/-- Naturality even for intertwiners that forget the integral grading. -/
theorem naturality {X' Y' : WeightModule D} (f : X.obj ⟶ X'.obj) (g : Y.obj ⟶ Y'.obj)
    (z : V) :
    TensorProduct.map f.hom.hom g.hom.hom (series X Y i c z) =
      series X' Y' i c (TensorProduct.map f.hom.hom g.hom.hom z) := by
  rw [series_eq X Y i c (le_max_left _ (bound X' Y' i)),
    series_eq X' Y' i c (le_max_right (bound X Y i) _)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [term, TensorProduct.map_tmul, f.comm, g.comm]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- The changes of the two integral weights cancel term by term. -/
theorem support (a : X.Index) (b : Y.Index) (a' : X.Index) (b' : Y.Index)
    (h : (X.p.basis.tensorProduct Y.p.basis).repr
      (series X Y i c (X.p.basis a ⊗ₜ[k] Y.p.basis b)) (a',b') ≠ 0) :
    X.p.degree a' + Y.p.degree b' = X.p.degree a + Y.p.degree b := by
  rw [series_tmul, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨n,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, Finsupp.smul_apply, Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul, smul_eq_mul] at hn
  have hn' := right_ne_zero_of_mul hn
  rw [X.p.shift .pos i n a a' (right_ne_zero_of_mul hn'),
    Y.p.shift .neg i n b b' (left_ne_zero_of_mul hn')]
  ext j
  simp only [Pi.add_apply, displacement, mul_neg]
  abel

/-- Commutation with the projection to any specified total weight. -/
theorem proj_series [CharZero k] (a : ι → ℤ) (z : V) :
    (X.p.tensor Y.p).proj a (series X Y i c z) =
      series X Y i c ((X.p.tensor Y.p).proj a z) := by
  let p := X.p.tensor Y.p
  let s : Module.End k (X.obj.tensor Y.obj).V := series X Y i c
  suffices h : p.proj a * s = s * p.proj a from
    LinearMap.congr_fun h z
  apply p.basis.ext
  rintro ⟨b,d⟩
  rw [Module.End.mul_apply, Module.End.mul_apply, WeightBasis.proj_basis]
  apply p.basis.ext_elem
  rintro ⟨b',d'⟩
  rw [WeightBasis.proj_repr]
  by_cases h : p.basis.repr (s (p.basis (b,d))) (b',d') = 0
  · split <;> split <;> simp_all only [map_zero, Finsupp.zero_apply]
  · have hd : p.degree (b',d') = p.degree (b,d) := by
      erw [Basis.tensorProduct_apply X.p.basis Y.p.basis b d] at h
      exact support X Y i c b d b' d' h
    rw [hd]
    split <;> simp only [map_zero, Finsupp.zero_apply]

/-- The coefficient of the simple-root factor for the positive R-matrix. -/
def coefficient (D : Datum k ι) (i : ι) (n : ℕ) : k :=
  (D.param i : k) ^ (n * (n-1) / 2) *
    ((D.param i : k) - (D.param i : k)⁻¹) ^ n * quantumFactorial (D.param i) n

@[simp] theorem coefficient_zero : coefficient D i 0 = 1 := by simp [coefficient]

@[simp] theorem coefficient_one :
    coefficient D i 1 = (D.param i : k) - (D.param i : k)⁻¹ := by
  simp [coefficient, quantumFactorial_succ, quantumInteger_one]

end RootSeries

open RootSeries

/-- The positive simple-root factor, before applying the Cartan operator. -/
def simpleRootFactor : V ≃ₗ[k] V :=
  LinearEquiv.ofBijective (series X Y i (coefficient D i))
    ((Module.End.isUnit_iff _).mp (series_isUnit X Y i _ (coefficient_zero i)))

theorem simpleRootFactor_tmul (x : X.obj.V) (y : Y.obj.V) :
    simpleRootFactor X Y i (x ⊗ₜ[k] y) =
      ∑ n ∈ Finset.range (bound X Y i + 1),
        coefficient D i n • (X.obj.ρ (dp D .pos i n) x ⊗ₜ[k] Y.obj.ρ (dp D .neg i n) y) :=
  series_tmul X Y i _ x y

/-- Truncation can be checked on the input vectors instead of the whole modules. -/
theorem simpleRootFactor_tmul_of_vanishing (x : X.obj.V) (y : Y.obj.V) (N : ℕ)
    (h : ∀ n > N, X.obj.ρ (dp D .pos i n) x = 0 ∨ Y.obj.ρ (dp D .neg i n) y = 0) :
    simpleRootFactor X Y i (x ⊗ₜ[k] y) =
      ∑ n ∈ Finset.range (N + 1),
        coefficient D i n • (X.obj.ρ (dp D .pos i n) x ⊗ₜ[k] Y.obj.ρ (dp D .neg i n) y) := by
  change series X Y i (coefficient D i) _ = _
  rw [series_eq X Y i _ (le_max_left _ N)]
  simp only [term, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ N)))
  intro n _ hn
  rw [Finset.mem_range] at hn
  rcases h n (by omega) with hx|hy
  · rw [hx, TensorProduct.zero_tmul, smul_zero]
  · rw [hy, TensorProduct.tmul_zero, smul_zero]

/-- On strings of length at most one this is the elementary shear. -/
theorem simpleRootFactor_tmul_short (x : X.obj.V) (y : Y.obj.V)
    (h : ∀ n > 1, X.obj.ρ (dp D .pos i n) x = 0 ∨ Y.obj.ρ (dp D .neg i n) y = 0) :
    simpleRootFactor X Y i (x ⊗ₜ[k] y) = x ⊗ₜ[k] y +
      ((D.param i : k) - (D.param i : k)⁻¹) •
        (X.obj.ρ (dp D .pos i 1) x ⊗ₜ[k] Y.obj.ρ (dp D .neg i 1) y) := by
  rw [simpleRootFactor_tmul_of_vanishing X Y i x y 1 h]
  simp [Finset.sum_range_succ]

/-- Only the constant term acts on tensors with a highest first factor. -/
theorem simpleRootFactor_highest {a : ι → ℤ} {x : X.obj.V} (hx : Highest D X.obj a x)
    (y : Y.obj.V) : simpleRootFactor X Y i (x ⊗ₜ[k] y) = x ⊗ₜ[k] y := by
  rw [simpleRootFactor_tmul_of_vanishing X Y i x y 0 (fun n hn => .inl (hx.killed i n hn))]
  simp

theorem simpleRootFactor_naturality {X' Y' : WeightModule D} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : V) :
    TensorProduct.map f.val.hom.hom g.val.hom.hom (simpleRootFactor X Y i z) =
      simpleRootFactor X' Y' i (TensorProduct.map f.val.hom.hom g.val.hom.hom z) :=
  naturality X Y i _ (X' := X') (Y' := Y') f.val g.val z

theorem simpleRootFactor_proj [CharZero k] (a : ι → ℤ) (z : V) :
    (X.p.tensor Y.p).proj a (simpleRootFactor X Y i z) =
      simpleRootFactor X Y i ((X.p.tensor Y.p).proj a z) :=
  proj_series X Y i _ a z

theorem simpleRootFactor_symm_proj [CharZero k] (a : ι → ℤ) (z : V) :
    (X.p.tensor Y.p).proj a ((simpleRootFactor X Y i).symm z) =
      (simpleRootFactor X Y i).symm ((X.p.tensor Y.p).proj a z) := by
  apply (simpleRootFactor X Y i).injective
  rw [← simpleRootFactor_proj, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end CatLib.QuantumGroup.Lusztig.WeightModule
