/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:03:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusComparison
public import CatLib.HopfAlgebra.Quantum.HighestQuotient
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
import Mathlib.Algebra.Lie.Sl2

/-! # Highest vectors under Frobenius pullback

The period generators satisfy the classical Serre relations. Applied to
a finite-dimensional representation, each pair either vanishes or gives
an sl₂ triple. Thus the classical highest-vector conditions suffice for
the negative string bounds after Frobenius pullback.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem lower_string {k V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {e f : Module.End k V}
    (he : ⁅⁅e,f⁆,e⁆ = (2 : ℤ) • e) (hf : ⁅⁅e,f⁆,f⁆ = -((2 : ℤ) • f))
    {y : V} {n : ℕ} (hy : ⁅e,f⁆ y = (n : k) • y) (ey : e y = 0) {m : ℕ} (hm : n < m) :
    (f ^ m) y = 0 := by
  by_cases h : ⁅e,f⁆ = 0
  · rw [h, zero_lie, eq_comm, neg_eq_zero, ← Int.cast_smul_eq_zsmul k,
      smul_eq_zero] at hf
    rw [hf.resolve_left (by norm_num), zero_pow (by omega : m ≠ 0), LinearMap.zero_apply]
  by_cases z : y = 0
  · rw [z, map_zero]
  have t : IsSl2Triple ⁅e,f⁆ e f :=
    ⟨h, rfl, by simpa only [two_smul] using he, by simpa only [two_smul] using hf⟩
  have p : t.HasPrimitiveVectorWith y (n : k) := ⟨z, hy, ey⟩
  have pn : (f ^ (n+1)) y = 0 := p.pow_toEnd_f_eq_zero_of_eq_nat rfl
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le hm
  rw [e, add_comm, pow_add, Module.End.mul_apply, pn, map_zero]

private theorem mapped_string {k V L : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [LieRing L] [LieAlgebra k L]
    (R : L →ₗ⁅k⁆ Module.End k V) {e f : L}
    (he : ⁅⁅e,f⁆,e⁆ = (2 : ℤ) • e) (hf : ⁅⁅e,f⁆,f⁆ = -((2 : ℤ) • f))
    {y : V} {n : ℕ} (hy : R ⁅e,f⁆ y = (n : k) • y) (ey : R e y = 0)
    {m : ℕ} (hm : n < m) : (R f ^ m) y = 0 := by
  have h₁ := congrArg R he
  have h₂ := congrArg R hf
  rw [LieHom.map_lie, LieHom.map_lie, map_zsmul] at h₁
  rw [LieHom.map_lie, LieHom.map_lie, map_neg, map_zsmul] at h₂
  rw [LieHom.map_lie] at hy
  exact lower_string h₁ h₂ hy ey hm

variable {k ι : Type} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "Fr" => frobeniusProjection D odd hl hp
local notation "U₀" => UniversalEnvelopingAlgebra k (quotientLie D)
local notation "E" => periodRoot D odd hl hp Half.pos
local notation "F" => periodRoot D odd hl hp Half.neg



/-- The classical highest weight conditions on the period Chevalley generators. -/
def PeriodHighest (b : ι → ℕ) (Y : FiniteModuleRep k U₀) (y : Y.V) : Prop :=
  ∀ i, Y.ρ (UniversalEnvelopingAlgebra.ι k ⁅E i, F i⁆) y = (b i : k) • y ∧
    Y.ρ (UniversalEnvelopingAlgebra.ι k (E i)) y = 0

variable {b : ι → ℕ} {Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (quotientLie D))} {y : Y.V}

theorem periodHighest_lower (hy : PeriodHighest D odd hl hp b Y y)
    (i : ι) {m : ℕ} (hm : b i < m) :
    ((Y.ρ (UniversalEnvelopingAlgebra.ι k (F i)) : Module.End k Y.V) ^ m) y = 0 := by
  let R := Y.ρ.toLieHom.comp (UniversalEnvelopingAlgebra.ι k)
  have t := period_serre_family D odd hl hp
  have he := t.lie_H_E i i
  have hf := t.lie_H_F i i
  rw [D.diag] at he hf
  exact mapped_string R he hf (hy i).1 (hy i).2 hm

theorem frobeniusPullback_boundedHighest (hy : PeriodHighest D odd hl hp b Y y) :
    BoundedHighest D (l • b) ((FiniteModuleRep.restrict k (Fr).toAlgHom).obj Y) y := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    change Y.ρ (Fr (specialize D (torus D i))) y =
      weight (D.param i) ((l * b i : ℕ) : ℤ) • y
    rw [frobeniusProjection_torus, map_one, Module.End.one_apply,
      weight, zpow_natCast, pow_mul, (hp i).pow_eq_one, one_pow, Units.val_one, one_smul]
  · intro i n hn
    change Y.ρ (Fr (dp D .pos i n)) y = 0
    rw [frobeniusProjection_dp]
    split
    · next h =>
      have hd := Nat.div_pos (Nat.le_of_dvd hn h) (by omega : 0 < l)
      obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [map_smul, LinearMap.smul_apply, map_pow, e, pow_succ, Module.End.mul_apply,
        (hy i).2, map_zero, smul_zero]
    · rw [map_zero, LinearMap.zero_apply]
  · intro i n hn
    change l * b i < n at hn
    change Y.ρ (Fr (dp D .neg i n)) y = 0
    rw [frobeniusProjection_dp]
    split
    · next h =>
      have ht : b i < n / l := by
        obtain ⟨d,rfl⟩ := h
        rw [Nat.mul_div_cancel_left _ (by omega : 0 < l)]
        exact lt_of_mul_lt_mul_left' hn
      rw [map_smul, LinearMap.smul_apply, map_pow, periodHighest_lower D odd hl hp hy i ht,
        smul_zero]
    · rw [map_zero, LinearMap.zero_apply]

theorem frobeniusTensor_boundedHighest {a : ι → ℕ} {X : FiniteModuleRep k (Specialized D)}
    {x : X.V} (hx : BoundedHighest D a X x) (hy : PeriodHighest D odd hl hp b Y y) :
    BoundedHighest D (a + l • b) (FiniteModuleRep.tensor X ((FiniteModuleRep.restrict k (Fr).toAlgHom).obj Y)) (x ⊗ₜ[k] y) :=
  hx.tensor D a (frobeniusPullback_boundedHighest D odd hl hp hy)

end CatLib.QuantumGroup.Lusztig
