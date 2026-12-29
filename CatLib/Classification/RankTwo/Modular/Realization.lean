/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:42:29 +08:00
-/
module

public import CatLib.Classification.RankTwo.Modular.Indicator
public import CatLib.Modular.PointedRealization
public import CatLib.Models.Fibonacci.Parameters
import CatLib.Modular.PositiveTwist

/-! # Realizability of complex modular data in rank two

No fusion rule or positivity is assumed. The second-indicator obstruction
is sufficient: the two surviving cases are realized by a signed pointed
category or by a conjugate of the Fibonacci ribbon category matching S
and T simultaneously.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter Fibonacci Fibonacci.Label
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (D : ModularDatum ℂ I)
  (hr : Fintype.card I = 2) {x : I} (hx : x ≠ D.vacuum)

local notation "o" => D.vacuum
local notation "d" => D.S o x
local notation "t" => Units.val ((D.T x)⁻¹)
local notation "m" => D.based.coeff x x x

private theorem fifth_root {z δ : ℂ} (hd : δ ^ 2 = 1 + δ)
    (he : z ^ 2 + δ * z + 1 = 0) : IsPrimitiveRoot z 5 ∧ δ = -(z + z⁻¹) := by
  have cyc : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    linear_combination z^2 * hd - (δ*z - (z^2+1) - z) * he
  have p : z ^ 5 = 1 := by linear_combination (z - 1) * cyc
  have ne : z ≠ 1 := by rintro rfl; norm_num at cyc
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h : IsPrimitiveRoot z 5 := (orderOf_eq_prime p ne) ▸ IsPrimitiveRoot.orderOf z
  refine ⟨h, mul_left_cancel₀ (h.ne_zero (by decide)) ?_⟩
  linear_combination he + mul_inv_cancel₀ (h.ne_zero (by decide))

include hr hx

theorem rankTwo_fibonacci_parameter (h : m = 1) :
    IsPrimitiveRoot t 5 ∧ d = -(t + (t)⁻¹) := by
  apply fifth_root
  · simpa only [h, Int.cast_one, one_mul] using D.rankTwo_dimension hr hx
  · simpa only [h, Int.cast_one, one_mul] using D.rankTwo_twist hr hx

private theorem labels (i : I) : i = o ∨ i = x := by
  have h : i ∈ ({o,x} : Finset I) := by rw [← D.rankTwo_labels hr hx]; simp
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

set_option maxHeartbeats 600000 in
/-- With Fibonacci multiplication the conjugate is chosen by the
specified twist. Its vacuum row is then forced by balancing. -/
theorem realizable_of_fibonacci (h : m = 1) : D.IsRealizable := by
  obtain ⟨hp,hd⟩ := D.rankTwo_fibonacci_parameter hr hx h
  obtain ⟨σ,ht,hδ⟩ := Fibonacci.exists_parameter hp
  let s : ℂ →+* ℂ := σ.toRingHom
  let := Conjugate.rigid s
  let := FusionCategory.ofExisting ℂ (Conjugate.Category s)
  let := BraidedFusionCategory.ofExisting ℂ (Conjugate.Category s)
  let f : I ≃ Label :=
    { toFun := fun i => if i = o then Label.vacuum else tau
      invFun := fun i => match i with | Label.vacuum => o | tau => x
      left_inv := by
        intro i
        rcases D.labels hr hx i with rfl | rfl <;> simp [hx]
      right_inv := by intro i; cases i <;> simp [hx] }
  let e := f.trans (Conjugate.labels s)
  let r := Conjugate.ribbon s
  have e₀ : e o = Conjugate.labels s Label.vacuum := by simp [e, f]
  have e₁ : e x = Conjugate.labels s tau := by simp [e, f, hx]
  have hu : e o = fusionUnitClass ℂ := e₀
  have H (a b : Label) : r.sMatrix ℂ (Conjugate.labels s a) (Conjugate.labels s b) =
      s (Fibonacci.S a b) := congrFun (congrFun (Conjugate.sMatrix_eq s) a) b
  have δ : s (dimension tau) = d := hδ.trans hd.symm
  have hs (i j : I) : r.sMatrix ℂ (e i) (e j) = D.S i j := by
    rcases D.labels hr hx i with hi | hi <;> rcases D.labels hr hx j with hj | hj <;> rw [hi,hj]
    · rw [e₀,H,D.dim_vacuum]
      exact map_one s
    · rw [e₀,e₁,H]
      exact δ
    · rw [e₁,e₀,H,D.symmetric.apply o x]
      exact δ
    · rw [e₁,H,D.rankTwo_diagonal hr hx]
      exact (map_neg s 1).trans (congrArg Neg.neg (map_one s))
  have hT (i : I) : twistScalar ℂ r (e i) = (↑(D.T i)⁻¹ : ℂ) := by
    rcases D.labels hr hx i with rfl | rfl
    · rw [hu, D.T_vacuum, inv_one, Units.val_one]
      exact twistScalar_vacuum_over ℂ r
    · rw [e₁]
      let α : (Conjugate.labels s tau).rep ≅
          (show Conjugate.Category s from GradedVec.line ℂ tau) :=
        SimpleClass.repOfIso (GradedVec.line ℂ tau)
      exact (twistScalar_of_iso (k := ℂ) r _ α (Conjugate.twist_line s tau)).trans ht
  exact ⟨Conjugate.Category s, inferInstance, inferInstance,
    ⟨D.categorificationOfMatrices r e hu hs hT⟩⟩

/-- For a complex rank-two datum, realizability is equivalent to having
one of the two categorifiable multiplication laws. -/
theorem rankTwo_realizable_iff_coeff : D.IsRealizable ↔ m = 0 ∨ m = 1 := by
  constructor
  · intro h
    apply (D.rankTwo_indicator_sq_iff hr hx).mp
    simpa only [D.rankTwo_dual hr hx, ite_true] using h.indicator_two_sq x
  · rintro (h | h)
    · apply D.realizable_of_pointed
      apply D.pointed_iff_dim_sq.mpr
      intro i
      rcases D.labels hr hx i with rfl | rfl
      · rw [D.dim_vacuum, one_pow]
      · simpa [h] using D.rankTwo_dimension hr hx
    · exact D.realizable_of_fibonacci hr hx h

/-- The numerical sign test is necessary and sufficient. -/
theorem rankTwo_realizable_iff_indicator :
    D.IsRealizable ↔ D.indicator 2 x ^ 2 = 1 :=
  (D.rankTwo_realizable_iff_coeff hr hx).trans (D.rankTwo_indicator_sq_iff hr hx).symm

/-- Equivalently, the nontrivial vacuum entry has square one or satisfies
the Fibonacci quadratic, including its nonpositive root. -/
theorem rankTwo_realizable_iff_dimension :
    D.IsRealizable ↔ d ^ 2 = 1 ∨ d ^ 2 = 1 + d := by
  rw [D.rankTwo_realizable_iff_coeff hr hx]
  have eq := D.rankTwo_dimension hr hx
  constructor
  · rintro (h | h)
    · left; simpa [h] using eq
    · right; simpa [h] using eq
  · rintro (h | h)
    · left
      have : (m : ℂ) * d = 0 := by linear_combination h - eq
      exact_mod_cast (mul_eq_zero.mp this).resolve_right (D.dim_ne_zero x)
    · right
      have : (m : ℂ) * d = 1 * d := by linear_combination h - eq
      exact_mod_cast mul_right_cancel₀ (D.dim_ne_zero x) this

end CatLib.ModularDatum
