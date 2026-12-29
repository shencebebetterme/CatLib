/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:50:54 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Coordinates
public import CatLib.GroupTheory.CyclicAssociator
public import CatLib.GroupTheory.IndicatorCyclic
import CatLib.GroupTheory.IndicatorConjugation

/-! # Tensor classes of cyclic pointed categories

The carry cocycles give every class in degree three. Their power factors
at a generator compute the class, and replacing the generator by its
`d`-th power multiplies the exponent by `d²`. No braiding is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Cyclic

open GroupIndicator Multiplicative

variable {n : ℕ} [NeZero n]

theorem order_gen (n : ℕ) [NeZero n] : orderOf (gen n) = n := by
  rw [gen, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

omit [NeZero n] in
theorem pow_order (g : LowRankPointed.Cyclic n) : g ^ n = 1 := by
  apply toAdd.injective
  simp [nsmul_eq_mul]

/-- The generator of the carry model is compatible with the standard
exponential character used for metric groups. -/
theorem power_root (a : ZMod n) :
    (GroupIndicator.Cyclic.root n ^ a.val) ^ n = LowRankPointed.root a := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, GroupIndicator.Cyclic.root_pow, ← Complex.exp_nat_mul]
  refine Eq.trans ?_ (rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar_val n a).symm
  congr 1
  ring

/-- A representative with period the root having exponent `a`. -/
def associator (a : ZMod n) : LowRankPointed.Cyclic n → LowRankPointed.Cyclic n →
    LowRankPointed.Cyclic n → ℂˣ :=
  GroupIndicator.Cyclic.kappa (GroupIndicator.Cyclic.root n ^ a.val)

theorem law (a : ZMod n) : IsAssociatorCocycle (associator a) := by
  apply GroupIndicator.Cyclic.cocycle
  rw [← Nat.cast_mul, zpow_natCast, ← pow_mul, Nat.mul_comm, pow_mul,
    GroupIndicator.Cyclic.primitive.pow_eq_one, one_pow]

omit [NeZero n] in
theorem normalized (a : ZMod n) : IsNormalizedAssociator (associator a) :=
  GroupIndicator.Cyclic.normalized _

theorem period (a : ZMod n) (x : LowRankPointed.Cyclic n) :
    factor (associator a) x n =
      LowRankPointed.root ((x.toAdd.val * x.toAdd.val) • a) := by
  rw [associator, GroupIndicator.Cyclic.factor_kappa, zpow_natCast, pow_order,
    GroupIndicator.Cyclic.rep_one, sub_zero, mul_assoc, zpow_mul, zpow_natCast, power_root]
  rw [GroupIndicator.Cyclic.rep, ← Nat.cast_mul, zpow_natCast, root_nsmul]

theorem period_gen (hn : 1 < n) (a : ZMod n) :
    factor (associator a) (gen n) n = LowRankPointed.root a := by
  let := Fact.mk hn
  rw [period, gen, toAdd_ofAdd, ZMod.val_one, one_mul, one_smul]

variable {ω : LowRankPointed.Cyclic n → LowRankPointed.Cyclic n →
  LowRankPointed.Cyclic n → ℂˣ}

/-- Every normalized associator has exactly one exponent in fixed coordinates. -/
theorem existsUnique (hn : 1 < n) (h : IsAssociatorCocycle ω) (h' : IsNormalizedAssociator ω) :
    ∃! a : ZMod n, AssociatorCohomologous ω (associator a) := by
  have torsion := h.factor_pow_order h' (gen n)
  rw [order_gen] at torsion
  obtain ⟨a,ha⟩ := exists_root _ torsion
  have test (b : ZMod n) : AssociatorCohomologous ω (associator b) ↔ a = b := by
    rw [h.cohomologous_iff_factor h' (law b) (normalized b) (gen n)
      (fun x => ⟨_, gen_pow_val x⟩), order_gen, period_gen hn, ← ha, root_injective.eq_iff]
  exact ⟨a,(test a).mpr rfl,fun _ e => ((test _).mp e).symm⟩

/-- The pullback action on the exponent is the square of the degree map. -/
theorem pull_iff (hn : 1 < n) (a b : ZMod n)
    (e : LowRankPointed.Cyclic n ≃* LowRankPointed.Cyclic n) :
    AssociatorCohomologous (associator a)
      (fun x y z => associator b (e x) (e y) (e z)) ↔
    a = ((e (gen n)).toAdd.val * (e (gen n)).toAdd.val) • b := by
  erw [(law a).cohomologous_iff_factor (normalized a) ((law b).comap e.toMonoidHom)
    ((normalized b).comap e.toMonoidHom) (gen n) (fun x => ⟨_,gen_pow_val x⟩),
    order_gen, period_gen hn, ← factor_map (associator b) e.toMonoidHom, period,
    root_injective.eq_iff]
  exact Iff.rfl

end CatLib.LowRankPointed.Cyclic
