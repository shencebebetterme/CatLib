/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.Integrable
public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeightString
public import CatLib.HopfAlgebra.Quantum.DividedPowerCoefficients

@[expose] public section
namespace CatLib

section

/-
Reflection of the weight spaces of an integrable module over `U_q(𝔤)`.
-/

/-!
# Reflection of weight spaces

Let `V` be a module over `U_q(𝔤)`, `q` not a root of unity, and `i` an index such that `E i` and
`F i` are locally nilpotent on `V`.  If a weight `wt` has `wt (root i) = d i * m`, then the weight
spaces of `wt` and of the reflected weight `wt - m • α_i` have the same dimension
(`finrank_weightSpace_reflect`): for `m ≥ 0` the operator `F i ^ m` is injective on the weight
space of `wt`, for `m ≤ 0` the operator `E i ^ (-m)` is.

This is the theory of `U_q(𝔰𝔩₂)`-strings, applied through
`CatLib.HopfAlgebra.Quantum.HighestWeight.WeightString` to the eigenspaces of `K (root i)`.
-/

noncomputable section

namespace QuantumGroup

section QNum

variable {k I : Type*} [Field k] (D : Datum k I) (i : I)

/-- The sum of the quantum integers along an initial segment of a weight string. -/
theorem sum_quantumInteger_string (M : ℤ) (b : ℕ) :
    ∑ s ∈ Finset.range (b + 1), quantumInteger k (D.param i) (M - 2 * s) =
      quantumInteger k (D.param i) (b + 1) * quantumInteger k (D.param i) (M - b) := by
  induction b with
  | zero => simp [Lusztig.quantumInteger_one]
  | succ b ih =>
    let v := D.param i
    let m : ℤ := M - ((b : ℤ) + 1)
    let a : ℤ := b + 1
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have e : M - (b : ℤ) = m + 1 := by unfold m; ring
    have e' : M - 2 * ((b : ℤ) + 1) = m + -a := by unfold a m; ring
    rw [e, e', quantumInteger_add v m 1, quantumInteger_add v m (-a),
      quantumInteger_add v a 1, quantumInteger_neg, neg_neg, Lusztig.quantumInteger_one]
    change _ = _ * quantumInteger k v m
    ring

theorem sum_quantumInteger_string_ne_zero
    (hq : ∀ n : ℕ, n ≠ 0 → D.q ^ n ≠ 1) (M b : ℕ) (hb : b < M) :
    ∑ s ∈ Finset.range (b + 1), quantumInteger k (D.param i) ((M : ℤ) - 2 * s) ≠ 0 := by
  have h (n : ℤ) (hn : 0 < n) : quantumInteger k (D.param i) n ≠ 0 := by
    apply div_ne_zero _ (sub_ne_zero.mpr (D.admissible i))
    rw [sub_ne_zero, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val]
    intro he
    have := Words.zpow_injective_of_not_root (Words.pow_d_not_root (C := D.toCartanDatum) hq i)
      (show (D.param i) ^ n = (D.param i) ^ (-n) from Units.ext he)
    omega
  rw [sum_quantumInteger_string]
  exact mul_ne_zero (h _ (by omega)) (h _ (by omega))

end QNum

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {P : Datum k I}
variable (R : LatticeDatum P Λ) (V : Type*) [AddCommGroup V] [Module k V]
  [Module R.AlgebraOf V] [IsScalarTower k R.AlgebraOf V]

/-- The eigenspace of `K (root i)` for the eigenvalue `q_i ^ m`, where `q_i = P.q ^ (d i)`. -/
def LatticeDatum.rootEigenspace (i : I) (m : ℤ) : Submodule k V where
  carrier := {x | R.toral (R.root i) • x = ((P.q ^ ((P.d i : ℤ) * m) : kˣ) : k) • x}
  add_mem' := by
    intro a b ha hb
    show R.toral (R.root i) • (a + b) = _ • (a + b)
    rw [smul_add, smul_add, show R.toral (R.root i) • a = _ from ha,
      show R.toral (R.root i) • b = _ from hb]
  zero_mem' := by
    show R.toral (R.root i) • (0 : V) = _ • (0 : V)
    rw [smul_zero, smul_zero]
  smul_mem' := by
    intro c x hx
    show R.toral (R.root i) • c • x = _ • c • x
    rw [smul_comm, show R.toral (R.root i) • x = _ from hx, smul_comm]

variable {R V}

/-- Membership in the eigenspace of `K (root i)`. -/
theorem LatticeDatum.mem_rootEigenspace {i : I} {m : ℤ} {x : V} :
    x ∈ LatticeDatum.rootEigenspace R V i m ↔
      R.toral (R.root i) • x = ((P.q ^ ((P.d i : ℤ) * m) : kˣ) : k) • x := Iff.rfl

/-- A weight space lies in the eigenspace of `K (root i)` given by the value of the weight on
`root i`. -/
theorem weightSpace_le_rootEigenspace {wt : Λ →+ ℤ} {i : I} {m : ℤ}
    (hm : wt (R.root i) = (P.d i : ℤ) * m) :
    weightSpace R V wt ≤ LatticeDatum.rootEigenspace R V i m := by
  intro x hx
  rw [LatticeDatum.mem_rootEigenspace, ← hm]
  exact hx (R.root i)

/-- On the eigenspace of `K (root i)` for `q_i ^ m`, the inverse `K (-root i)` acts by
`q_i ^ (-m)`. -/
theorem LatticeDatum.K_neg_root_smul {i : I} {m : ℤ} {x : V} (hx : x ∈ LatticeDatum.rootEigenspace R V i m) :
    R.toral (-R.root i) • x = ((P.q ^ (-((P.d i : ℤ) * m)) : kˣ) : k) • x := by
  have h1 : R.toral (-R.root i) • R.toral (R.root i) • x = x := by
    rw [← mul_smul, ← R.toral_add, neg_add_cancel, R.toral_zero, one_smul]
  rw [LatticeDatum.mem_rootEigenspace.mp hx, smul_comm] at h1
  calc R.toral (-R.root i) • x
      = ((P.q ^ (-((P.d i : ℤ) * m)) : kˣ) : k) • ((P.q ^ ((P.d i : ℤ) * m) : kˣ) : k) •
          R.toral (-R.root i) • x := by
        rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul]
    _ = ((P.q ^ (-((P.d i : ℤ) * m)) : kˣ) : k) • x := by rw [h1]

/-- `E i` raises the eigenvalue of `K (root i)` by two steps. -/
theorem LatticeDatum.E_smul_mem_rootEigenspace {i : I} {m : ℤ} {x : V}
    (hx : x ∈ LatticeDatum.rootEigenspace R V i m) :
    R.raising i • x ∈ LatticeDatum.rootEigenspace R V i (m + 2) := by
  rw [LatticeDatum.mem_rootEigenspace, ← mul_smul, LatticeDatum.raising, R.toral_mul_E, weight, smul_assoc, mul_smul,
    LatticeDatum.mem_rootEigenspace.mp hx, smul_comm (R.ofRoot (E P i)), smul_smul, ← Units.val_mul, ← zpow_add,
    R.compatible, P.diag]
  congr 3
  ring

/-- `F i` lowers the eigenvalue of `K (root i)` by two steps. -/
theorem LatticeDatum.F_smul_mem_rootEigenspace {i : I} {m : ℤ} {x : V}
    (hx : x ∈ LatticeDatum.rootEigenspace R V i m) :
    R.lowering i • x ∈ LatticeDatum.rootEigenspace R V i (m - 2) := by
  rw [LatticeDatum.mem_rootEigenspace, ← mul_smul, LatticeDatum.lowering, R.toral_mul_F, weight, ← Units.val_inv_eq_inv_val, ← zpow_neg, smul_assoc, mul_smul,
    LatticeDatum.mem_rootEigenspace.mp hx, smul_comm (R.ofRoot (F P i)), smul_smul, ← Units.val_mul, ← zpow_add,
    R.compatible, P.diag]
  congr 3
  ring

/-- The commutator of `E i` and `F i` acts on the eigenspace of `K (root i)` for `q_i ^ m` by
the quantum integer `[m]` at `q_i`. -/
theorem LatticeDatum.E_smul_F_smul_sub {i : I} {m : ℤ} {x : V}
    (hx : x ∈ LatticeDatum.rootEigenspace R V i m) :
    R.raising i • R.lowering i • x - R.lowering i • R.raising i • x
      = quantumInteger k (P.param i) m • x := by
  have h1 := congrArg (fun a : R.AlgebraOf => a • x)
    (sub_eq_iff_eq_add'.mpr (R.isRep_generators.e_f i))
  change (R.raising i * R.lowering i - R.lowering i * R.raising i) • x =
    (P.coeff i • (R.toral (R.root i) - R.toral (-R.root i))) • x at h1
  rw [sub_smul, mul_smul, mul_smul, smul_assoc, sub_smul,
    LatticeDatum.mem_rootEigenspace.mp hx, LatticeDatum.K_neg_root_smul hx, ← sub_smul, smul_smul (P.coeff i)] at h1
  rw [h1, Datum.coeff, quantumInteger, div_eq_inv_mul]
  have e (n : ℤ) : (P.param i : k) ^ n = ((P.q ^ ((P.d i : ℤ) * n) : kˣ) : k) := by
    rw [Datum.param, ← Units.val_zpow_eq_zpow_val, ← zpow_natCast P.q (P.d i), ← zpow_mul]
  rw [e, e, mul_neg]

/-- On a vector of the eigenspace of `K (root i)` for `q_i ^ m`, `m ≥ 0`, that is killed by a
power of `E i`, the operator `F i ^ m` is injective. -/
theorem LatticeDatum.eq_zero_of_F_pow_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {i : I} {m : ℕ}
    {x : V} (hx : x ∈ LatticeDatum.rootEigenspace R V i m) (hE : x ∈ LatticeDatum.nilE R V i)
    (hF : R.lowering i ^ m • x = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := hE
  refine WeightString.pow_apply_eq_zero_imp (E := Algebra.lsmul k k V (R.raising i))
    (F := Algebra.lsmul k k V (R.lowering i)) (W := LatticeDatum.rootEigenspace R V i)
    (c := quantumInteger k (P.param i)) (fun m x hx => LatticeDatum.E_smul_mem_rootEigenspace hx)
    (fun m x hx => LatticeDatum.F_smul_mem_rootEigenspace hx)
    (fun m x hx => LatticeDatum.E_smul_F_smul_sub hx)
    (sum_quantumInteger_string_ne_zero P i hq) N hx ?_ ?_
  · rw [← LatticeDatum.pow_smul_eq]
    exact hN
  · rw [← LatticeDatum.pow_smul_eq]
    exact hF

/-- On a vector of the eigenspace of `K (root i)` for `q_i ^ (-m)`, `m ≥ 0`, that is killed by
a power of `F i`, the operator `E i ^ m` is injective. -/
theorem LatticeDatum.eq_zero_of_E_pow_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {i : I} {m : ℕ}
    {x : V} (hx : x ∈ LatticeDatum.rootEigenspace R V i (-(m : ℤ))) (hF : x ∈ LatticeDatum.nilF R V i)
    (hE : R.raising i ^ m • x = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := hF
  refine WeightString.pow_apply_eq_zero_imp (E := Algebra.lsmul k k V (R.lowering i))
    (F := Algebra.lsmul k k V (R.raising i)) (W := fun m => LatticeDatum.rootEigenspace R V i (-m))
    (c := quantumInteger k (P.param i)) (fun m x hx => ?_) (fun m x hx => ?_) (fun m x hx => ?_)
    (sum_quantumInteger_string_ne_zero P i hq) N hx ?_ ?_
  · have h := LatticeDatum.F_smul_mem_rootEigenspace hx
    have e : -m - 2 = -(m + 2) := by ring
    rw [e] at h
    exact h
  · have h := LatticeDatum.E_smul_mem_rootEigenspace hx
    have e : -m + 2 = -(m - 2) := by ring
    rw [e] at h
    exact h
  · have h := LatticeDatum.E_smul_F_smul_sub hx
    rw [quantumInteger_neg, neg_smul] at h
    show R.lowering i • R.raising i • x - R.raising i • R.lowering i • x = _
    rw [← neg_sub, h, neg_neg]
  · rw [← LatticeDatum.pow_smul_eq]
    exact hN
  · rw [← LatticeDatum.pow_smul_eq]
    exact hE

/-- Powers of `F i` lower the weight by multiples of the simple root. -/
theorem LatticeDatum.F_pow_smul_mem_weightSpace {wt : Λ →+ ℤ} {x : V} (hx : x ∈ weightSpace R V wt)
    (i : I) (n : ℕ) :
    R.lowering i ^ n • x ∈ weightSpace R V (wt - n • R.pairing i) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h := F_smul_mem_weightSpace ih i
    rw [pow_succ', mul_smul]
    have e : wt - (n + 1) • R.pairing i = wt - n • R.pairing i - R.pairing i := by
      rw [add_smul, one_smul]
      abel
    rw [e]
    exact h

/-- Powers of `E i` raise the weight by multiples of the simple root. -/
theorem LatticeDatum.E_pow_smul_mem_weightSpace {wt : Λ →+ ℤ} {x : V} (hx : x ∈ weightSpace R V wt)
    (i : I) (n : ℕ) :
    R.raising i ^ n • x ∈ weightSpace R V (wt + n • R.pairing i) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h := E_smul_mem_weightSpace ih i
    rw [pow_succ', mul_smul]
    have e : wt + (n + 1) • R.pairing i = wt + n • R.pairing i + R.pairing i := by
      rw [add_smul, one_smul]
      abel
    rw [e]
    exact h

/-- If `E i` and `F i` are locally nilpotent on `V` and `wt (root i) = d i * m`, there is an
injective linear map from the weight space of `wt` to that of the reflected weight
`wt - m • α_i`. -/
theorem exists_injective_weightSpace_reflect (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) (i : I)
    (hEnil : LatticeDatum.nilE R V i = ⊤) (hFnil : LatticeDatum.nilF R V i = ⊤) {wt : Λ →+ ℤ} {m : ℤ}
    (hm : wt (R.root i) = (P.d i : ℤ) * m) :
    ∃ φ : weightSpace R V wt →ₗ[k] weightSpace R V (wt - m • R.pairing i),
      Function.Injective φ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have hmap : ∀ x ∈ weightSpace R V wt, Algebra.lsmul k k V (R.lowering i ^ n) x ∈
        weightSpace R V (wt - (n : ℤ) • R.pairing i) := by
      intro x hx
      have := LatticeDatum.F_pow_smul_mem_weightSpace hx i n
      rwa [← natCast_zsmul] at this
    refine ⟨(Algebra.lsmul k k V (R.lowering i ^ n)).restrict hmap, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro x hx0
    have h0 : R.lowering i ^ n • (x : V) = 0 := congrArg Subtype.val hx0
    exact Subtype.ext (LatticeDatum.eq_zero_of_F_pow_smul_eq_zero hq
      (weightSpace_le_rootEigenspace hm x.2) (by rw [hEnil]; trivial) h0)
  · have hmap : ∀ x ∈ weightSpace R V wt, Algebra.lsmul k k V (R.raising i ^ n) x ∈
        weightSpace R V (wt - (-(n : ℤ)) • R.pairing i) := by
      intro x hx
      have := LatticeDatum.E_pow_smul_mem_weightSpace hx i n
      rwa [neg_smul, sub_neg_eq_add, natCast_zsmul]
    refine ⟨(Algebra.lsmul k k V (R.raising i ^ n)).restrict hmap, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro x hx0
    have h0 : R.raising i ^ n • (x : V) = 0 := congrArg Subtype.val hx0
    exact Subtype.ext (LatticeDatum.eq_zero_of_E_pow_smul_eq_zero hq
      (weightSpace_le_rootEigenspace hm x.2) (by rw [hFnil]; trivial) h0)

/-- If `E i` and `F i` are locally nilpotent on `V` and `wt (root i) = d i * m`, the weight
spaces of `wt` and of the reflected weight `wt - m • α_i` have the same dimension. -/
theorem finrank_weightSpace_reflect (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) (i : I)
    (hEnil : LatticeDatum.nilE R V i = ⊤) (hFnil : LatticeDatum.nilF R V i = ⊤) {wt : Λ →+ ℤ} {m : ℤ}
    (hm : wt (R.root i) = (P.d i : ℤ) * m) :
    Module.finrank k (weightSpace R V wt)
      = Module.finrank k (weightSpace R V (wt - m • R.pairing i)) := by
  obtain ⟨φ, hφ⟩ := exists_injective_weightSpace_reflect hq i hEnil hFnil hm
  have hm' : (wt - m • R.pairing i) (R.root i) = (P.d i : ℤ) * (-m) := by
    rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hm, R.compatible, P.diag, smul_eq_mul]
    ring
  obtain ⟨ψ, hψ⟩ := exists_injective_weightSpace_reflect hq i hEnil hFnil hm'
  have e : wt - m • R.pairing i - (-m) • R.pairing i = wt := by
    rw [neg_smul]
    abel
  have h1 := LinearMap.rank_le_of_injective φ hφ
  have h2 := LinearMap.rank_le_of_injective ψ hψ
  rw [e] at h2
  unfold Module.finrank
  rw [le_antisymm h1 h2]

/-- If `E i` and `F i` are locally nilpotent on `V` and `wt (root i) = d i * m`, the reflected
weight `wt - m • α_i` of a weight of `V` is a weight of `V`. -/
theorem weightSpace_reflect_ne_bot (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) (i : I)
    (hEnil : LatticeDatum.nilE R V i = ⊤) (hFnil : LatticeDatum.nilF R V i = ⊤) {wt : Λ →+ ℤ} {m : ℤ}
    (hm : wt (R.root i) = (P.d i : ℤ) * m) (h : weightSpace R V wt ≠ ⊥) :
    weightSpace R V (wt - m • R.pairing i) ≠ ⊥ := by
  obtain ⟨φ, hφ⟩ := exists_injective_weightSpace_reflect hq i hEnil hFnil hm
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp h
  intro hbot
  have h1 : (φ ⟨x, hx⟩ : V) = 0 := (Submodule.eq_bot_iff _).mp hbot _ (φ ⟨x, hx⟩).2
  have h2 : φ ⟨x, hx⟩ = 0 := Subtype.ext h1
  have h3 : (⟨x, hx⟩ : weightSpace R V wt) = 0 := hφ (by rw [h2, map_zero])
  exact hx0 (congrArg Subtype.val h3)

end QuantumGroup

end

end
