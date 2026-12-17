/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:50:40 +08:00
-/
module

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Restricting a logarithmic action to infinitesimal thickenings

Work on a chart with local equation `q` for the divisor. The logarithmic
Leibniz rule only needs to be checked on multiplication by `q`. The
quotient Lie module inherits the commutator identity, hence flatness.
-/

@[expose] public section
namespace CatLib.ConformalBlocks
variable {K R L M : Type*} [CommRing K] [CommRing R] [Algebra K R]
  [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower K R M] [LieRingModule L M] [LieModule K L M]

/-- The image of multiplication by `q^n` on the module of sections, over
the ground ring of constants. -/
def powerSections (K : Type*) [CommRing K] (M : Type*) [AddCommGroup M]
    [Module K M] [Module R M] [Algebra K R] [IsScalarTower K R M]
    (q : R) (n : ℕ) : Submodule K M :=
  LinearMap.range (q ^ n • (LinearMap.id : M →ₗ[K] M))

variable (q : R) (a : L → R)
  (h : ∀ (x : L) (m : M), ⁅x, q • m⁆ = q • (⁅x, m⁆ + a x • m))

include h in
/-- If a logarithmic field has normal coefficient `x(q) = q a(x)`, then
its action preserves every power of the ideal of the divisor. -/
theorem logAction_pow (x : L) (n : ℕ) (m : M) :
    ⁅x, q ^ n • m⁆ = q ^ n • (⁅x, m⁆ + n • (a x • m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, h, ih, smul_comm (a x) (q ^ n), ← smul_add,
      ← mul_smul, add_assoc, succ_nsmul]

/-- The relations for restriction to the nth thickening form a Lie submodule.
Taking the Lie quotient gives the restricted action (BK 7.6.5(i)). -/
def thickeningRelations (K : Type*) [CommRing K] [Algebra K R] [LieAlgebra K L]
    [Module K M] [IsScalarTower K R M] [LieModule K L M] (n : ℕ)
    (h : ∀ (x : L) (m : M), ⁅x, q • m⁆ = q • (⁅x, m⁆ + a x • m)) :
    LieSubmodule K L M where
  toSubmodule := powerSections K M q (n + 1)
  lie_mem {x m} hm := by
    obtain ⟨v, rfl⟩ := hm
    exact ⟨_, (logAction_pow q a h x (n + 1) v).symm⟩

/-- For a regular connection, the field `q • x` acts by `q • ∇ₓ`, hence
acts trivially on the special fiber (BK 7.6.5(ii)). -/
theorem regularAction_specialFiber (h : ∀ (x : L) (m : M),
    ⁅x, q • m⁆ = q • (⁅x, m⁆ + a x • m)) (x : L) (D : M → M)
    (hx : ∀ m, ⁅x, m⁆ = q • D m) (v : M ⧸ thickeningRelations q a K 0 h) :
    ⁅x, v⁆ = 0 := by
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
  rw [← LieModuleHom.map_lie, hx]
  rw [LieSubmodule.Quotient.mk_eq_zero]
  refine ⟨D m, ?_⟩
  change q ^ (0 + 1) • D m = _
  rw [pow_one]

/-- On the nth thickening no terms above degree n contribute to the
homogeneous sewing sum with coefficients `(-q)^d` (BK 7.8.6). -/
theorem sewingSum_truncate (v : ℕ → M) {n b : ℕ} (hb : n + 1 ≤ b)
    (hq : q ^ (n + 1) = 0) :
    ∑ d ∈ Finset.range b, (-q) ^ d • v d =
      ∑ d ∈ Finset.range (n + 1), (-q) ^ d • v d := by
  symm
  apply Finset.sum_subset (Finset.range_mono hb)
  intro d _ hd
  have hle := le_of_not_gt (mt Finset.mem_range.mpr hd)
  rw [neg_pow, pow_eq_zero_of_le hle hq, mul_zero, zero_smul]

end CatLib.ConformalBlocks
