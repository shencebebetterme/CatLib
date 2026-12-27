/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:00 +08:00
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo
public import CatLib.HopfAlgebra.Quantum.SL2.VermaTensor

/-! # The weight-two model in a tensor power of quantum sl₂ Verma modules -/

@[expose] public section
noncomputable section

namespace CatLib.LawrenceKrammer.WeightTwo
open QuantumSL2Generator CatLib.QuantumSL2 CatLib.QuantumSL2.Verma Hopf

variable {k : Type*} [Field k] (q s : kˣ) {n : ℕ}

local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "d" => (Q - Q⁻¹)
local notation "δ" => (S - S⁻¹)

/-- The index of a single lowering at position i from the right. -/
def unitWord (i : Fin n) : Fin n → ℕ := Pi.single i 1

/-- Single lowering in the rescaled basis. -/
def first (i : Fin n) : Tensor k n := S⁻¹ ^ i.val • word k (unitWord i)

/-- Two lowerings in the rescaled basis. When i = j this is a double lowering. -/
def second (i j : Fin n) : Tensor k n :=
  (S⁻¹ ^ i.val * S⁻¹ ^ j.val) • word k (unitWord i + unitWord j)

theorem second_comm (i j : Fin n) : second s i j = second s j i := by
  rw [second, second, mul_comm, add_comm]

theorem K_second (i j : Fin n) :
    tensorPowerRep (Verma.rep q s) n (gen q K) (second s i j) =
      (S ^ n * Q⁻¹ ^ 4) • second s i j := by
  rw [second, map_smul, K_word, smul_comm]
  simp [Finset.sum_add_distrib, unitWord, Pi.single_apply]

private theorem den_raise_one (hd : d ≠ 0) : d * raiseCoeff q s 1 = δ := by
  simp [raiseCoeff, quantumInteger, div_self hd, mul_div_cancel₀ _ hd]

private theorem den_raise_two (hd : d ≠ 0) :
    d * raiseCoeff q s 2 = raiseTwoCoeff q s := by
  have h2 : quantumInteger k q 2 = Q + Q⁻¹ := by
    rw [quantumInteger, div_eq_iff hd]
    norm_num [zpow_neg]
    ring
  rw [raiseCoeff, mul_div_cancel₀ _ hd]
  simp [h2, raiseTwoCoeff]

theorem E_double (hd : d ≠ 0) (i : Fin n) :
    d • tensorPowerRep (Verma.rep q s) n (gen q E) (second s i i) =
      raiseTwoCoeff q s • first s i := by
  rw [second, map_smul, E_word, Finset.sum_eq_single i]
  · have h : (∑ j ∈ Finset.Iio i, (unitWord i + unitWord i) j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [unitWord, (Finset.mem_Iio.mp hj).ne]
    rw [h, show (unitWord i + unitWord i) i = 2 by simp [unitWord],
      show unitWord i + unitWord i - Pi.single i 1 = unitWord i by
        funext p; exact Nat.add_sub_cancel _ _]
    simp only [mul_zero, pow_zero, mul_one, first, smul_smul]
    congr 1
    rw [← den_raise_two q s hd, inv_pow]
    field_simp
  · intro j _ hj
    simp [unitWord, hj]
  · simp

theorem E_mixed (hd : d ≠ 0) (i j : Fin n) (hij : i < j) :
    d • tensorPowerRep (Verma.rep q s) n (gen q E) (second s i j) =
      δ • (first s j + Q⁻¹ ^ 2 • first s i) := by
  rw [second, map_smul, E_word, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_eq_single (s := Finset.univ.erase i) j]
  · have hi : (∑ p ∈ Finset.Iio i, (unitWord i + unitWord j) p) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hpi := Finset.mem_Iio.mp hp
      simp [unitWord, hpi.ne, (hpi.trans hij).ne]
    have hj : (∑ p ∈ Finset.Iio j, (unitWord i + unitWord j) p) = 1 := by
      simp [unitWord, Finset.sum_add_distrib, Pi.single_apply, hij]
    rw [hi, hj, show (unitWord i + unitWord j) i = 1 by simp [unitWord, hij.ne],
      show (unitWord i + unitWord j) j = 1 by simp [unitWord, hij.ne'],
      show unitWord i + unitWord j - Pi.single j 1 = unitWord i by
        funext p; exact Nat.add_sub_cancel _ _,
      show unitWord i + unitWord j - Pi.single i 1 = unitWord j by
        funext p; exact Nat.add_sub_cancel_left _ _]
    simp only [mul_zero, pow_zero, mul_one, first, smul_add, smul_smul]
    rw [← den_raise_one q s hd, inv_pow, inv_pow]
    congr 2 <;> field_simp
  · intro m hm hmj
    simp [unitWord, hmj, (Finset.mem_erase.mp hm).1]
  · simp [hij.ne']


/-- A linear realization of the two sorts of finite coordinates in the tensor power. -/
def realize (n : ℕ) : Space k →ₗ[k] Tensor k n :=
  LinearMap.coprod
    (Finsupp.linearCombination k fun p : ℕ × ℕ =>
      if h : p.1 < n ∧ p.2 < n then second s ⟨p.1,h.1⟩ ⟨p.2,h.2⟩ else 0)
    (Finsupp.linearCombination k fun i : ℕ =>
      if h : i < n then second s ⟨i,h⟩ ⟨i,h⟩ else 0)

theorem realize_D (i : Fin n) : realize s n (D i.val) = second s i i := by
  simp [realize, D]

theorem realize_W (i j : Fin n) : realize s n (W i.val j.val) = second s i j := by
  simp [realize, W]

local instance : AddCommGroup (Tensor k n) := Module.addCommMonoidToAddCommGroup k

/-- One highest vector per increasing pair. -/
def column (p : Pair n) : Tensor k n :=
  raiseTwoCoeff q s • second s p.1.1 p.1.2 -
    δ • (second s p.1.2 p.1.2 + Q⁻¹ ^ 2 • second s p.1.1 p.1.1)

theorem E_column (hd : d ≠ 0) (p : Pair n) :
    tensorPowerRep (Verma.rep q s) n (gen q E) (column q s p) = 0 := by
  apply (smul_right_injective _ hd)
  dsimp only
  rw [smul_zero, column, map_sub, map_smul, map_smul, map_add, map_smul, smul_sub,
    smul_comm d (raiseTwoCoeff q s), E_mixed q s hd _ _ p.2, smul_comm d δ, smul_add d,
    E_double q s hd, smul_comm d (Q⁻¹ ^ 2), E_double q s hd]
  module

/-- Linear extension of the pair basis. -/
def columns (n : ℕ) : (Pair n → k) →ₗ[k] Tensor k n :=
  Fintype.linearCombination k (column q s)

theorem realize_lift (x : Pair n → k) :
    realize s n (lift q s (emb n x)) = columns q s n x := by
  rw [emb_apply, map_sum, map_sum]
  change _ = ∑ p : Pair n, x p • column q s p
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, map_smul, lift_single, map_sub, map_smul, map_smul, map_add,
    map_smul, realize_D, realize_D, realize_W]
  simp [column]

/-- Level two inside the tensor product. -/
def tensorLevel (n : ℕ) : Submodule k (Tensor k n) :=
  Submodule.span k {x | ∃ i j : Fin n, x = second s i j}

/-- The kernel of the quantum-group raising operator on level two. -/
def tensorHighest (n : ℕ) : Submodule k (Tensor k n) :=
  tensorLevel s n ⊓ LinearMap.ker (tensorPowerRep (Verma.rep q s) n (gen q E))

theorem second_mem (i j : Fin n) : second s i j ∈ tensorLevel s n :=
  Submodule.subset_span ⟨i, j, rfl⟩

theorem columns_mem (hd : d ≠ 0) (x : Pair n → k) : columns q s n x ∈ tensorHighest q s n := by
  change ∑ p : Pair n, x p • column q s p ∈ tensorHighest q s n
  apply Submodule.sum_mem
  intro p _
  refine Submodule.smul_mem _ _ ⟨?_, E_column q s hd p⟩
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (second_mem _ _ _))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (second_mem _ _ _)
      (Submodule.smul_mem _ _ (second_mem _ _ _))))

private def coordinate (m : Fin n → ℕ) : Tensor k n →ₗ[k] k :=
  (Basis.piTensorProduct
    (fun _ : Fin n => Finsupp.basisSingleOne : Fin n → Module.Basis ℕ k (ℕ →₀ k))).coord
    (m ∘ Fin.rev)

private theorem coordinate_word (m m' : Fin n → ℕ) :
    coordinate m (word k m') = if m' = m then 1 else 0 := by
  classical
  let b := Basis.piTensorProduct
    (fun _ : Fin n => Finsupp.basisSingleOne : Fin n → Module.Basis ℕ k (ℕ →₀ k))
  have hw : word k m' = b (m' ∘ Fin.rev) := by simp [word, b, Verma.v, Function.comp_def]
  rw [hw]
  change b.repr (b (m' ∘ Fin.rev)) (m ∘ Fin.rev) = _
  rw [Module.Basis.repr_self_apply]
  congr 1
  exact propext ⟨fun e => funext fun i => by simpa using congrFun e i.rev, fun e => by rw [e]⟩

private theorem pair_index_eq {a b i j : Fin n} (hab : a ≤ b) (hij : i < j) :
    unitWord a + unitWord b = unitWord i + unitWord j ↔ a = i ∧ b = j := by
  refine ⟨fun e => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  have ha := congrFun e a
  have hi := congrFun e i
  have hj := congrFun e j
  simp only [unitWord, Pi.add_apply, Pi.single_apply] at ha hi hj
  split_ifs at ha hi hj <;> omega

private theorem coordinate_column (p t : Pair n) :
    coordinate (unitWord p.1.1 + unitWord p.1.2) (column q s t) =
      if t = p then raiseTwoCoeff q s * (S⁻¹ ^ t.1.1.val * S⁻¹ ^ t.1.2.val) else 0 := by
  have hd (i : Fin n) : unitWord i + unitWord i ≠ unitWord p.1.1 + unitWord p.1.2 := by
    rw [Ne, pair_index_eq le_rfl p.2]
    exact fun h => p.2.ne (h.1.symm.trans h.2)
  simp only [column, second, map_sub, map_smul, map_add, coordinate_word, ite_eq_right (hd _),
    mul_zero, zero_add, sub_zero, smul_eq_mul, pair_index_eq t.2.le p.2]
  simp only [Subtype.ext_iff, Prod.ext_iff]
  split <;> simp

theorem columns_injective (hr : raiseTwoCoeff q s ≠ 0) :
    Function.Injective (columns q s n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  funext p
  have h := congrArg (coordinate (unitWord p.1.1 + unitWord p.1.2)) hx
  change coordinate _ (∑ t : Pair n, x t • column q s t) = _ at h
  simp only [map_sum, map_smul, coordinate_column, smul_eq_mul, map_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact (mul_eq_zero.mp h).resolve_right (by simp [hr])


private def diagonal (n : ℕ) : (Fin n → k) →ₗ[k] Tensor k n :=
  Fintype.linearCombination k fun i => second s i i

private theorem level_le_sup (hr : raiseTwoCoeff q s ≠ 0) :
    tensorLevel s n ≤ LinearMap.range (columns q s n) ⊔ LinearMap.range (diagonal s n) := by
  let U := LinearMap.range (columns q s n) ⊔ LinearMap.range (diagonal s n)
  have hd (i : Fin n) : second s i i ∈ U :=
    Submodule.mem_sup_right ⟨Pi.single i 1, by
      rw [diagonal, Fintype.linearCombination_apply_single, one_smul]⟩
  have hm (i j : Fin n) (hij : i < j) : second s i j ∈ U := by
    let p : Pair n := ⟨(i,j),hij⟩
    have h : column q s p ∈ U :=
      Submodule.mem_sup_left ⟨Pi.single p 1, by
        rw [columns, Fintype.linearCombination_apply_single, one_smul]⟩
    have hr' : raiseTwoCoeff q s • second s i j ∈ U := by
      have hh := U.add_mem h (U.smul_mem δ (U.add_mem (hd j) (U.smul_mem (Q⁻¹ ^ 2) (hd i))))
      simpa only [column, p, sub_add_cancel] using hh
    simpa only [inv_smul_smul₀ hr] using U.smul_mem (raiseTwoCoeff q s)⁻¹ hr'
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i,j,rfl⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact hm i j h
  · exact hd i
  · rw [second_comm]; exact hm j i h

private theorem E_diagonal_injective (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0)
    (y : Fin n → k)
    (hy : tensorPowerRep (Verma.rep q s) n (gen q E) (diagonal s n y) = 0) : y = 0 := by
  have hi : Function.Injective (unitWord (n := n)) := by
    intro i j h
    by_contra hn
    have := congrFun h i
    simp [unitWord, hn] at this
  have hlin := (word_independent k n).comp unitWord hi
  have h : ∑ i : Fin n, (y i * raiseTwoCoeff q s * S⁻¹ ^ i.val) • word k (unitWord i) = 0 := by
    rw [← smul_zero d, ← hy]
    change _ = d • tensorPowerRep (Verma.rep q s) n (gen q E) (∑ i : Fin n, y i • second s i i)
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_comm d _, E_double q s hd, first, smul_smul, smul_smul, mul_assoc]
  funext i
  have e := Fintype.linearIndependent_iff.mp hlin _ h i
  simpa [hr] using e

/-- The scaled pair combinations span precisely the level-two tensor vectors killed by E. -/
theorem range_columns (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0) (n : ℕ) :
    LinearMap.range (columns q s n) = tensorHighest q s n := by
  refine le_antisymm (LinearMap.range_le_iff_comap.mpr ?_) ?_
  · exact eq_top_iff.mpr fun x _ => columns_mem q s hd x
  · intro v hv
    obtain ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, rfl⟩ := Submodule.mem_sup.mp (level_le_sup q s hr hv.1)
    have h := (LinearMap.mem_ker.mp hv.2)
    rw [map_add, LinearMap.mem_ker.mp (columns_mem q s hd x).2, zero_add] at h
    exact ⟨x, by rw [E_diagonal_injective q s hd hr y h, map_zero, add_zero]⟩

/-- The coordinate model is the actual quantum-group highest space in the tensor product. -/
def tensorEquiv (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0) (n : ℕ) :
    highest q s n ≃ₗ[k] tensorHighest q s n :=
  (equiv hr n).symm.trans (((LinearEquiv.ofInjective (columns q s n) (columns_injective q s hr))).trans
    (LinearEquiv.ofEq _ _ (range_columns q s hd hr n)))

theorem tensorEquiv_apply (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0) (v : highest q s n) :
    (tensorEquiv q s hd hr n v).val = realize s n v.val := by
  obtain ⟨x,rfl⟩ := (equiv hr n).surjective v
  rw [equiv_apply, realize_lift]
  change columns q s n ((equiv hr n).symm (equiv hr n x)) = _
  rw [LinearEquiv.symm_apply_apply]

end CatLib.LawrenceKrammer.WeightTwo
end
