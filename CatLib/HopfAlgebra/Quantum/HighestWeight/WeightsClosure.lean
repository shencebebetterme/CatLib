/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeightsBasic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.Submodule.Lattice
public import CatLib.HopfAlgebra.Quantum.CompleteReducibility

@[expose] public section
namespace CatLib

/-
First properties of weight spaces of modules over the quantum group `U_q(𝔤)`.
-/

/-!
# Weight spaces of `U_q(𝔤)`-modules: first properties

* `mem_weightSpace_iff`: membership in a weight space, unfolded.
* `E_smul_mem_weightSpace`, `F_smul_mem_weightSpace`, `K_smul_mem_weightSpace`: `E i` raises the
  weight by the `i`-th simple root `R.pairing i`, `F i` lowers it, `K μ` preserves it.
* `weightSpace_inf_eq_bot`: weight spaces whose characters differ meet in `0`.
* `mem_weightSpace_of_closure`: it is enough to test the eigenvalue condition on generators of
  the lattice; `mem_weightSpace_rootLattice_iff` is the case of the root lattice.
* `character_congr`: isomorphic modules have the same character.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {P : Datum k I} {R : LatticeDatum P Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module R.AlgebraOf V]
  [IsScalarTower k R.AlgebraOf V]

/-- A vector lies in the weight space of weight `wt` exactly when every `K μ` multiplies it by
`P.q ^ (wt μ)`. -/
theorem mem_weightSpace_iff {wt : Λ →+ ℤ} {v : V} :
    v ∈ weightSpace R V wt ↔ ∀ μ : Λ, R.toral μ • v = ((P.q ^ wt μ : kˣ) : k) • v :=
  Iff.rfl

/-- `K μ` preserves every weight space. -/
theorem K_smul_mem_weightSpace {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace R V wt) (μ : Λ) :
    R.toral μ • v ∈ weightSpace R V wt := by
  rw [hv μ]
  exact Submodule.smul_mem _ _ hv

/-- `E i` maps the weight space of weight `wt` into that of weight `wt + α_i`, where the simple
root `α_i` is the additive map `R.pairing i`. -/
theorem E_smul_mem_weightSpace {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace R V wt) (i : I) :
    R.raising i • v ∈ weightSpace R V (wt + R.pairing i) := by
  intro μ
  rw [← mul_smul, LatticeDatum.raising, R.toral_mul_E, weight, smul_assoc, mul_smul, hv μ, smul_comm (R.ofRoot (E P i)), ← mul_smul,
    ← Units.val_mul, ← zpow_add, AddMonoidHom.add_apply, add_comm]

/-- `F i` maps the weight space of weight `wt` into that of weight `wt - α_i`, where the simple
root `α_i` is the additive map `R.pairing i`. -/
theorem F_smul_mem_weightSpace {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace R V wt) (i : I) :
    R.lowering i • v ∈ weightSpace R V (wt - R.pairing i) := by
  intro μ
  rw [← mul_smul, LatticeDatum.lowering, R.toral_mul_F, weight, ← Units.val_inv_eq_inv_val, ← zpow_neg, smul_assoc, mul_smul, hv μ, smul_comm (R.ofRoot (F P i)), ← mul_smul,
    ← Units.val_mul, ← zpow_add, AddMonoidHom.sub_apply, neg_add_eq_sub]

/-- Two weight spaces meet in `0` as soon as some `K μ` acts on them by different scalars. -/
theorem weightSpace_inf_eq_bot {wt wt' : Λ →+ ℤ} {μ : Λ}
    (h : ((P.q ^ wt μ : kˣ) : k) ≠ ((P.q ^ wt' μ : kˣ) : k)) :
    weightSpace R V wt ⊓ weightSpace R V wt' = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  have e : (((P.q ^ wt μ : kˣ) : k) - ((P.q ^ wt' μ : kˣ) : k)) • v = 0 := by
    rw [sub_smul, ← h1 μ, ← h2 μ, sub_self]
  rcases smul_eq_zero.mp e with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) h
  · exact h0

/-- If `P.q` is not a root of unity, the weight spaces of two different weights meet in `0`. -/
theorem weightSpace_inf_eq_bot_of_ne (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {wt wt' : Λ →+ ℤ}
    (h : wt ≠ wt') : weightSpace R V wt ⊓ weightSpace R V wt' = ⊥ := by
  obtain ⟨μ, hμ⟩ : ∃ μ, wt μ ≠ wt' μ := by
    by_contra hcon
    exact h (AddMonoidHom.ext fun μ => not_not.mp fun hμ => hcon ⟨μ, hμ⟩)
  refine weightSpace_inf_eq_bot (μ := μ) fun hval => ?_
  have h1 : P.q ^ (wt μ - wt' μ) = 1 := by
    rw [zpow_sub, Units.ext hval, mul_inv_cancel]
  have hne : wt μ - wt' μ ≠ 0 := sub_ne_zero.mpr hμ
  have h2 : P.q ^ (wt μ - wt' μ).natAbs = 1 := by
    rcases Int.natAbs_eq (wt μ - wt' μ) with e | e
    · rw [← zpow_natCast, ← e, h1]
    · have : P.q ^ (-(wt μ - wt' μ)) = 1 := by rw [zpow_neg, h1, inv_one]
      rw [← zpow_natCast]
      rw [e, neg_neg] at this
      exact this
  exact hq _ (Int.natAbs_ne_zero.mpr hne) h2

/-- The eigenvalue condition defining a weight space only has to be checked on a set of elements
that generates the lattice `Λ` as a group. -/
theorem mem_weightSpace_of_closure {S : Set Λ} (hS : AddSubgroup.closure S = ⊤) {wt : Λ →+ ℤ}
    {v : V} (h : ∀ μ ∈ S, R.toral μ • v = ((P.q ^ wt μ : kˣ) : k) • v) :
    v ∈ weightSpace R V wt := by
  intro μ
  have hμ : μ ∈ AddSubgroup.closure S := by rw [hS]; trivial
  induction hμ using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [R.toral_zero, one_smul, map_zero, zpow_zero, Units.val_one, one_smul]
  | add x y _ _ hx hy =>
    rw [R.toral_add, mul_smul, hy, smul_comm, hx, ← mul_smul, ← Units.val_mul, ← zpow_add,
      map_add, add_comm]
  | neg x _ hx =>
    have e : R.toral (-x) • R.toral x • v = v := by
      rw [← mul_smul, ← R.toral_add, neg_add_cancel, R.toral_zero, one_smul]
    rw [hx, smul_comm] at e
    have e2 : ((P.q ^ (-wt x) : kˣ) : k) • ((P.q ^ wt x : kˣ) : k) • R.toral (-x) • v =
        ((P.q ^ (-wt x) : kˣ) : k) • v := by rw [e]
    rw [← mul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul] at e2
    rw [e2, map_neg]

section RootLattice

variable {W : Type*} [AddCommGroup W] [Module k W] [Module P.rootLattice.AlgebraOf W]
  [IsScalarTower k P.rootLattice.AlgebraOf W]

/-- For the root lattice datum, a vector has weight `wt` exactly when each generator
`K_i = K (single i 1)` multiplies it by `P.q ^ (wt (single i 1))`. -/
theorem mem_weightSpace_rootLattice_iff {wt : (I →₀ ℤ) →+ ℤ} {v : W} :
    v ∈ weightSpace P.rootLattice W wt ↔
      ∀ i, P.rootLattice.toral (Finsupp.single i 1) • v =
        ((P.q ^ wt (Finsupp.single i 1) : kˣ) : k) • v := by
  constructor
  · intro h i
    exact h _
  · intro h
    refine mem_weightSpace_of_closure P.closure_range_root ?_
    rintro μ ⟨i, rfl⟩
    exact h i

/-- For the root lattice datum, a module is of type 1 exactly when it is spanned by the vectors
on which every `K_i` acts as multiplication by a power `q_i ^ m_i` of `q_i = P.q ^ (d i)`, with
integers `m_i`. -/
theorem isTypeOne_rootLattice_iff :
    IsTypeOne P.rootLattice W ↔
      Submodule.span k {v : W | ∃ m : I → ℤ, ∀ i,
        P.rootLattice.toral (Finsupp.single i 1) • v =
          ((P.q ^ ((P.d i : ℤ) * m i) : kˣ) : k) • v} = ⊤ := by
  rw [isTypeOne_iff_iSup]
  constructor
  · intro h
    rw [eq_top_iff, ← h]
    refine iSup₂_le fun wt hwt => ?_
    intro v hv
    refine Submodule.subset_span ⟨fun i => wt (Finsupp.single i 1) / (P.d i : ℤ), fun i => ?_⟩
    have e : (P.d i : ℤ) * (wt (Finsupp.single i 1) / (P.d i : ℤ)) = wt (Finsupp.single i 1) :=
      Int.mul_ediv_cancel' (hwt i)
    rw [e]
    exact hv _
  · intro h
    rw [eq_top_iff, ← h, Submodule.span_le]
    rintro v ⟨m, hm⟩
    let wt : (I →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun i => zmultiplesHom ℤ ((P.d i : ℤ) * m i)
    have hwt : ∀ i, wt (Finsupp.single i 1) = (P.d i : ℤ) * m i := by
      intro i
      simp [wt]
    have hv : v ∈ weightSpace P.rootLattice W wt := by
      rw [mem_weightSpace_rootLattice_iff]
      intro i
      rw [hwt i]
      exact hm i
    have hint : ∀ i, (P.d i : ℤ) ∣ wt (P.rootLattice.root i) := by
      intro i
      exact ⟨m i, hwt i⟩
    exact Submodule.mem_iSup_of_mem wt (Submodule.mem_iSup_of_mem hint hv)

end RootLattice

section Character

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {P : Datum k I} {R : LatticeDatum P Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module R.AlgebraOf V]
  [IsScalarTower k R.AlgebraOf V]

/-- Isomorphic modules have the same character. -/
theorem character_congr {W : Type*} [AddCommGroup W] [Module k W] [Module R.AlgebraOf W]
    [IsScalarTower k R.AlgebraOf W] (e : V ≃ₗ[R.AlgebraOf] W) :
    character R V = character R W := by
  unfold character
  refine finsum_congr fun wt => ?_
  have hmap : (weightSpace R V wt).map (e.restrictScalars k : V →ₗ[k] W) =
      weightSpace R W wt := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩ μ
      show R.toral μ • e v = _ • e v
      rw [← map_smul, hv μ]
      exact (e.restrictScalars k).map_smul _ v
    · intro hw
      refine ⟨e.symm w, fun μ => ?_, e.apply_symm_apply w⟩
      rw [← map_smul, hw μ]
      exact (e.symm.restrictScalars k).map_smul _ w
  rw [← hmap, LinearEquiv.finrank_map_eq (e.restrictScalars k)]

end Character

end QuantumGroup
