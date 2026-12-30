/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:13:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusUniqueness
public import CatLib.HopfAlgebra.Quantum.RestrictedSimple
import CatLib.LinearAlgebra.PureTensor

/-! # The Steinberg isomorphism for simple highest-weight modules

The restricted factor stays irreducible on the small quantum group.
On the tensor of the two highest vectors the period binomial reads off
the classical weight. This identifies the tensor product, in both orders,
with any simple integral module of the predicted highest weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory Hopf Finset TensorProduct
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    {a b : ι → ℕ} {X : FiniteModuleRep k (Specialized D)} {x : X.V}
    {Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (quotientLie D))} {y : Y.V}
local notation "Fr" => frobeniusProjection D odd hl hp
local notation "W" => CategoryTheory.Functor.obj (FiniteModuleRep.restrict k (BialgHom.toAlgHom Fr)) Y
local notation "Z" => FiniteModuleRep.tensor X W
local notation "E" => periodRoot D odd hl hp Half.pos
local notation "F" => periodRoot D odd hl hp Half.neg

include hl hp in
private theorem period_tensor_aux {U : FiniteModuleRep k (Specialized D)}
    (hx : BoundedHighest D a X x) (ha : ∀ i, a i < l)
    (i : ι) (s : Half) (v : U.V)
    (zero : ∀ {r : ℕ}, 0 < r → r < l → U.ρ (dp D s i r) = 0) :
    (FiniteModuleRep.tensor X U).ρ (dp D s i l) (x ⊗ₜ[k] v) =
      x ⊗ₜ[k] U.ρ (dp D s i l) v := by
  have ki (n : ℕ) : X.ρ (specialize D (torusInv D i) ^ n) x =
      weight (D.param i) (n * -(a i : ℤ)) • x := by
    induction n with
    | zero => simp [weight_zero]
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, hx.weight.torusInv_apply,
        smul_smul, ← weight_add, Nat.cast_succ, add_mul, one_mul]
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D s i l)) = _
  cases s <;> first | rw [coproduct_pos] | rw [coproduct_neg]
  all_goals
    rw [map_sum, sum_eq_single_of_mem (0,l) (mem_antidiagonal.mpr (zero_add _))]
    · simp only [TensorProduct.map_tmul, FiniteModuleRep.eval_apply, dp_zero,
        Nat.cast_zero, neg_zero, zero_mul, weight_zero, one_smul, pow_zero, mul_one, one_mul,
        map_one, Module.End.one_apply]
      all_goals rw [ki, period_weight D hp, one_smul]
    · rintro ⟨r,t⟩ ht hne
      rw [mem_antidiagonal] at ht
      simp only [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply, map_mul,
        Module.End.mul_apply] at ht ⊢
      have hr : r ≠ 0 := fun e => hne (Prod.ext e (show t = l by omega))
      by_cases et : t = 0
      · have er : r = l := by omega
        first | rw [er,hx.killed i l (by omega), zero_tmul, smul_zero]
              | rw [er,hx.lower i l (ha i), map_zero, zero_tmul, smul_zero]
      · rw [zero (by omega : 0 < t) (by omega)]
        simp

private theorem period_tensor (hx : BoundedHighest D a X x) (ha : ∀ i, a i < l)
    (i : ι) (s : Half) (v : Y.V) :
    (Z).ρ (dp D s i l) (x ⊗ₜ[k] v) =
      x ⊗ₜ[k] Y.ρ (UniversalEnvelopingAlgebra.ι k (periodRoot D odd hl hp s i)) v := by
  have zero {r : ℕ} (hr : 0 < r) (hrl : r < l) : (W).ρ (dp D s i r) = 0 := by
    change Y.ρ (Fr (dp D s i r)) = 0
    rw [frobeniusProjection_dp, ite_eq_right (Nat.not_dvd_of_pos_of_lt hr hrl), map_zero]
  rw [period_tensor_aux hl hp hx ha i s v zero]
  change x ⊗ₜ[k] Y.ρ (Fr (dp D s i l)) v = _
  rw [frobeniusProjection_period]

theorem steinberg_binomial (hx : BoundedHighest D a X x) (ha : ∀ i, a i < l)
    (hy : PeriodHighest D odd hl hp b Y y) (i : ι) :
    (Z).ρ (toralBinomial D i 0 l) (x ⊗ₜ[k] y) = (b i : k) • (x ⊗ₜ[k] y) := by
  have h := frobeniusTensor_boundedHighest D odd hl hp hx hy
  rw [← h.toHighest.diagonal, period_tensor odd hl hp hx ha, period_tensor odd hl hp hx ha]
  let R := Y.ρ.toLieHom.comp (UniversalEnvelopingAlgebra.ι k)
  have hw : R ⁅E i, F i⁆ y = (b i : k) • y := (hy i).1
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, show R (E i) y = 0 from (hy i).2, map_zero, sub_zero] at hw
  change x ⊗ₜ[k] R (E i) (R (F i) y) = _
  rw [hw, tmul_smul]

include odd hl hp in
private theorem choose_period_weight (i : ι) {r : ℕ} (hr : r < l) (m : ℕ) :
    quantumChoose (D.param i) (r + l*m) l = (m : k) := by
  induction m with
  | zero => simp [quantumChoose_eq_zero _ hr]
  | succ m ih =>
    rw [Nat.mul_succ, ← add_assoc, quantumChoose_add_order (hp i) odd hl _ le_rfl,
      ih, ite_eq_left rfl, Nat.cast_succ]

variable [Fintype ι] [IsAlgClosed k]

/-- The isomorphism is normalized on the highest vector. Its composite
with the flip intertwines the tensor action in the reverse order. -/
theorem GradedHighest.steinberg (hedge : ∀ i j, i ≠ j → D.mult i j < l)
    (hc : D.toCartanDatum.IsFiniteType) (ha : ∀ i, a i < l)
    {M : WeightModule D} [Simple M] {v : M.obj.V} (hx : GradedHighest a M v)
    (hy : PeriodHighest D odd hl hp b Y y) (ny : y ≠ 0) (hσ : IsIrreducibleRep Y.ρ)
    {N : WeightModule D} [Simple N] {z : N.obj.V}
    (hz : Highest D N.obj (fun i => ((a + l • b) i : ℤ)) z) (nz : z ≠ 0)
    (iz : N.IntegralWeight (fun i => ((a + l • b) i : ℤ)) z) :
    ∃ e : N.obj.V ≃ₗ[k] (M.obj.V ⊗[k] Y.V), e z = v ⊗ₜ[k] y ∧
      IsRepHom N.obj.ρ (tensorRep M.obj.ρ (Y.ρ.comp (Fr).toAlgHom)) e.toLinearMap ∧
      IsRepHom N.obj.ρ (tensorRep (Y.ρ.comp (Fr).toAlgHom) M.obj.ρ)
        (e.trans (TensorProduct.comm k M.obj.V Y.V)).toLinearMap := by
  let A := FiniteModuleRep.tensor M.obj W
  have hs : IsIrreducibleRep A.ρ := (hx.steinberg_irreducible odd hl hp hedge hc ha hσ).1
  have ht := frobeniusTensor_boundedHighest D odd hl hp hx.toBoundedHighest hy
  have hχ (i : ι) : ∃ c : k, N.obj.ρ (toralBinomial D i 0 l) z = c • z ∧
      A.ρ (toralBinomial D i 0 l) (v ⊗ₜ[k] y) = c • (v ⊗ₜ[k] y) := by
    refine ⟨b i, ?_, steinberg_binomial odd hl hp hx.toBoundedHighest ha hy i⟩
    rw [iz.binomial i 0 (a i + l*b i) l (by simp), choose_period_weight odd hl hp i (ha i)]
  obtain ⟨e,ev,he⟩ := Highest.equiv_of_period odd hl hp hz nz iz ht.toHighest hχ hc hs
    (tmul_ne_zero_of_ne_zero k hx.ne_zero ny)
  exact ⟨e,ev,he,(frobeniusTensor_flip D odd hl hp M.obj.ρ Y.ρ (torus_period hp M)).comp he⟩

end CatLib.QuantumGroup.Lusztig
