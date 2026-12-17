/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:50:35 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumDimensions
public import CatLib.LieTheory.HighestWeight.WeylCharacter
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # The rank-one Weyl module at a root of unity -/

@[expose] public section
namespace CatLib.SlTwo

variable {k : Type*} [Field k]

/-- In a subspace stable under a diagonal operator with distinct eigenvalues,
a vector with a nonzero `i`th coordinate forces the `i`th coordinate line to lie
in the subspace. Applying `D - d j` successively kills the unwanted coordinates. -/
theorem single_mem_of_diagonal_stable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → k) (hd : Function.Injective d) (W : Submodule k (ι → k))
    (stable : ∀ z ∈ W, (fun j ↦ d j * z j) ∈ W) {v : ι → k} (hv : v ∈ W)
    (i : ι) (hi : v i ≠ 0) : Pi.single i (1 : k) ∈ W := by
  classical
  have eliminate (s : Finset ι) (hs : i ∉ s) :
      ∃ z ∈ W, z i ≠ 0 ∧ ∀ j ∈ s, z j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, hi, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨z, hz, hzi, hzs⟩ := ih (fun h ↦ hs (Finset.mem_insert_of_mem h))
      have hij : i ≠ j := fun h ↦ hs (h ▸ Finset.mem_insert_self _ _)
      let w : ι → k := (fun l ↦ d l * z l) - d j • z
      have eq (l : ι) : w l = (d l - d j) * z l := (sub_mul _ _ _).symm
      refine ⟨w, W.sub_mem (stable z hz) (W.smul_mem _ hz), ?_, ?_⟩
      · rw [eq]; exact mul_ne_zero (sub_ne_zero.mpr (hd.ne hij)) hzi
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · simp [eq]
        · simp [eq, hzs l hl]
  obtain ⟨z, hz, hzi, hzs⟩ := eliminate (Finset.univ.erase i) (by simp)
  convert W.smul_mem (z i)⁻¹ hz using 1
  ext j
  by_cases h : j = i
  · subst j; simp [hzi]
  · simp [h, hzs j (by simp [h])]

/-- The diagonal weights on the Weyl string in increasing order are
`q^(2i-n)`. This expression uses only natural powers. -/
def weylStringWeight (q : kˣ) (n : ℕ) (i : Fin (n + 1)) : k :=
  ((q : k) ^ 2) ^ i.val * ((q : k)⁻¹) ^ n

/-- The raising generator on the Weyl string, with lowest basis vector first. -/
noncomputable def weylRaise (q : kˣ) (n : ℕ) : Module.End k (Fin (n+1) → k) :=
  (Pi.basisFun k _).constr k (Fin.lastCases 0 fun i : Fin n ↦
    quantumInteger k q (i.val + 1 : ℕ) • Pi.single i.succ 1)

/-- The lowering generator on the same divided-power basis. -/
noncomputable def weylLower (q : kˣ) (n : ℕ) : Module.End k (Fin (n+1) → k) :=
  (Pi.basisFun k _).constr k (Fin.cases 0 fun i : Fin n ↦
    quantumInteger k q (n - i.val : ℕ) • Pi.single i.castSucc 1)

/-- For generic `q`, or for `n < orderOf(q²)`, every subspace stable under the three generators
on the divided-power Weyl basis is zero or the whole module. The basis is
ordered from lowest weight to highest weight. In that order `E` raises index
`i` with coefficient `[i+1]`, and `F` lowers it with coefficient `[n−i+1]`. -/
theorem weylString_irreducible (q : kˣ) (hq : (q : k) ≠ (q : k)⁻¹) (n : ℕ)
    (hn : orderOf ((q : k)^2) = 0 ∨ n < orderOf ((q : k) ^ 2)) (W : Submodule k (Fin (n + 1) → k))
    (E F : Module.End k (Fin (n + 1) → k))
    (hE : ∀ i : Fin n, E (Pi.single i.castSucc 1) =
      quantumInteger k q (i.val + 1 : ℕ) • Pi.single i.succ 1)
    (hF : ∀ i : Fin n, F (Pi.single i.succ 1) =
      quantumInteger k q (n - i.val : ℕ) • Pi.single i.castSucc 1)
    (stableE : ∀ v ∈ W, E v ∈ W) (stableF : ∀ v ∈ W, F v ∈ W)
    (stableK : ∀ v ∈ W, (fun i ↦ weylStringWeight q n i * v i) ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  have distinct : Function.Injective (weylStringWeight q n) := by
    intro i j he
    have h := mul_right_cancel₀ (pow_ne_zero n (inv_ne_zero q.ne_zero)) he
    rcases hn with hz | hn
    · have hz' : orderOf (q^2) = 0 := by rwa [← orderOf_units, Units.val_pow_eq_pow_val]
      apply Fin.ext
      apply (injective_pow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp hz'))
      exact Units.ext h
    · exact Fin.ext (pow_injOn_Iio_orderOf (show i.val < _ by omega) (show j.val < _ by omega) h)
  have nonzero (m : ℕ) (hpos : 0 < m) (hm : m ≤ n) : quantumInteger k q m ≠ 0 := by
    intro h
    have hd := (quantumInteger_eq_zero_iff q hq m).mp h
    rcases hn with hz | hn
    · exact hpos.ne' (by simpa [hz] using hd)
    · exact (Nat.le_of_dvd hpos hd).not_gt (by omega)
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have atIndex := single_mem_of_diagonal_stable _ distinct W stableK hv i hi
  let P (j : Fin (n + 1)) := Pi.single j (1 : k) ∈ W
  have down (j : Fin n) (h : P j.succ) : P j.castSucc := by
    have h' := stableF _ h
    rw [hF] at h'
    exact (W.smul_mem_iff (nonzero _ (by omega) (by omega))).mp h'
  have up (j : Fin n) (h : P j.castSucc) : P j.succ := by
    have h' := stableE _ h
    rw [hE] at h'
    exact (W.smul_mem_iff (nonzero _ (by omega) (by omega))).mp h'
  have toZero (j : Fin (n+1)) : P j → P 0 :=
    Fin.induction (fun h ↦ h) (fun l ih h ↦ ih (down l h)) j
  have all (j : Fin (n+1)) : P j := Fin.induction (toZero i atIndex) up j
  apply top_unique
  intro w _
  rw [← (Pi.basisFun k (Fin (n+1))).sum_repr w]
  exact W.sum_mem fun j _ ↦ W.smul_mem _ (by simpa [P] using all j)

/-- The trace of the Cartan generator on the Weyl string is `[n+1]` even when
the module is reducible. Its weights are `q^(-n), q^(2-n), …, q^n`. -/
theorem weylString_trace (q : kˣ) (hq : (q : k) ≠ (q : k)⁻¹) (n : ℕ) :
    (Matrix.diagonal (weylStringWeight q n)).trace = quantumInteger k q (n + 1 : ℕ) := by
  rw [Matrix.trace_diagonal, quantumInteger, eq_div_iff (sub_ne_zero.mpr hq)]
  have weight (i : Fin (n+1)) : weylStringWeight q n i =
      (q : k)^i.val * (↑q⁻¹ : k)^(n-i.val) := by
    have hi : i.val ≤ n := by omega
    have split : ((q : k)⁻¹)^n = ((q : k)⁻¹)^(n-i.val) * ((q : k)⁻¹)^i.val := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [weylStringWeight, pow_two, mul_pow, Units.val_inv_eq_inv_val, split, inv_pow]
    field_simp
    simp [q.ne_zero]
  simp_rw [weight]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (q : k)^i * (↑q⁻¹ : k)^(n-i))]
  simpa only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, inv_pow] using
    LieTheory.slTwo_character_identity n q

/-- At the book's parameter `q = exp(πi/κ)`, the order of `q²` is `κ`. -/
theorem orderOf_weylParameter_sq (κ : ℕ) (hκ : κ ≠ 0) :
    orderOf (Complex.exp (Real.pi * Complex.I / κ) ^ 2) = κ := by
  rw [sq, ← Complex.exp_add]
  rw [show (Real.pi : ℂ) * Complex.I / κ + Real.pi * Complex.I / κ =
    2 * Real.pi * Complex.I / κ by ring]
  exact (Complex.isPrimitiveRoot_exp κ hκ).eq_orderOf.symm

/-- The three explicit Weyl generators have no nontrivial common invariant subspace
for generic `q` or below the order of `q²`. Invariance under the
full divided-power algebra implies invariance under these three generators. -/
theorem weylString_invariantSubspaces (q : kˣ) (hq : (q : k) ≠ (q : k)⁻¹) (n : ℕ)
    (hn : orderOf ((q : k)^2) = 0 ∨ n < orderOf ((q : k) ^ 2)) (W : Submodule k (Fin (n + 1) → k))
    (stableE : ∀ v ∈ W, weylRaise q n v ∈ W) (stableF : ∀ v ∈ W, weylLower q n v ∈ W)
    (stableK : ∀ v ∈ W, (fun i ↦ weylStringWeight q n i * v i) ∈ W) : W = ⊥ ∨ W = ⊤ := by
  apply weylString_irreducible q hq n hn W _ _ _ _ stableE stableF stableK
  · intro i
    rw [← Pi.basisFun_apply, weylRaise, Module.Basis.constr_basis, Fin.lastCases_castSucc]
  · intro i
    rw [← Pi.basisFun_apply, weylLower, Module.Basis.constr_basis, Fin.cases_succ]

/-- In rank one the defining character on the torus is twice the cosine.
It separates the orbits generated by reflection and translation by `2κ`
in the unshifted weight coordinate. -/
theorem fundamentalCharacter_eq_iff_affineOrbit (κ x y : ℝ) (hκ : κ ≠ 0) :
    2 * Real.cos (Real.pi * x / κ) = 2 * Real.cos (Real.pi * y / κ) ↔
      ∃ j : ℤ, y = 2 * j * κ + x ∨ y = 2 * j * κ - x := by
  rw [mul_right_inj' (two_ne_zero : (2 : ℝ) ≠ 0), Real.cos_eq_cos_iff]
  apply exists_congr
  intro j
  have eq (y z : ℝ) : Real.pi * y / κ = Real.pi * z / κ ↔ y = z := by
    rw [div_left_inj' hκ, mul_right_inj' Real.pi_ne_zero]
  convert (or_congr (eq y (2 * j * κ + x)) (eq y (2 * j * κ - x))) using 2 <;>
    field_simp

/-- The Weyl dimension extended to an arbitrary real highest weight `μ` in type A₁. -/
noncomputable def extendedQuantumDimension (κ μ : ℝ) : ℝ :=
  Real.sin (Real.pi * (μ + 1) / κ) / Real.sin (Real.pi / κ)

/-- Under a translated Weyl reflection of the shifted weight, the rank-one
dimension changes sign. Translations alone preserve it. -/
theorem extendedQuantumDimension_affine (κ μ : ℝ) (hκ : κ ≠ 0) (j : ℤ) :
    extendedQuantumDimension κ (μ + 2 * j * κ) = extendedQuantumDimension κ μ ∧
    extendedQuantumDimension κ (-μ - 2 + 2 * j * κ) = -extendedQuantumDimension κ μ := by
  have positive : Real.pi * (μ + 2 * j * κ + 1) / κ =
      Real.pi * (μ+1) / κ + j * (2 * Real.pi) := by field_simp; ring
  have negative : Real.pi * (-μ - 2 + 2 * j * κ + 1) / κ =
      -(Real.pi * (μ+1) / κ) + j * (2 * Real.pi) := by field_simp; ring
  simp [extendedQuantumDimension, positive, negative, Real.sin_add_int_mul_two_pi, neg_div]

end CatLib.SlTwo
