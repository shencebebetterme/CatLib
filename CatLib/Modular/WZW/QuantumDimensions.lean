/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:45:53 +08:00
-/
module

public import CatLib.Modular.WZW.Alcove
public import CatLib.Modular.WeylDimensionProduct

/-! # The Weyl quantum dimension product for WZW weights

We use the basic form in which long roots have squared length two.
Pair a shifted weight with each positive root, including short roots,
and take the product of sines divided by its value at ρ. The product
is strictly positive in the entire shifted alcove. Its integral
exponents use the same lacing factor as the quantum group parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open scoped Classical
open Real

namespace DynkinType
variable (t : DynkinType)

/-- Positive roots of the canonical based root system. -/
abbrev PositiveRoot := {i : (t.realisation ℝ).idx // (t.base ℝ).IsPos i}

instance positiveRootFintype : Fintype t.PositiveRoot := Fintype.ofFinite _

/-- Each simple root as a positive root, retaining the original node order. -/
def simplePositive (j : Fin t.rank) : t.PositiveRoot :=
  ⟨t.simpleIndex ℝ j, (t.base ℝ).isPos_of_mem_support (t.simpleIndex ℝ j).property⟩

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ}

/-- The pairing of `λ + ρ` with a positive root. -/
def rootValue (a : Weight t k) (i : t.PositiveRoot) : ℝ :=
  (t.rootPairing ℝ).root' i a.shifted

/-- Every positive root, including each short root, pairs strictly
between zero and the shifted level. -/
theorem rootValue_mem (a : Weight t k) (i : t.PositiveRoot) :
    a.rootValue i ∈ Set.Ioo 0 (t.shiftedLevel k : ℝ) := by
  have hp : 0 < (t.shiftedLevel k : ℝ) := by exact_mod_cast t.shiftedLevel_pos k
  have h := (t.shifted_mem_iff k a.val a.shifted a.coordinates_shifted).mpr a.property
  rw [RootPairing.mem_fundamentalAlcove_iff_forall_isPos] at h
  specialize h i i.property
  rw [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hp),
    inv_mul_lt_iff₀ hp, mul_one] at h
  exact h

theorem rootSine_pos (a : Weight t k) (i : t.PositiveRoot) :
    0 < sin (π * a.rootValue i / t.shiftedLevel k) := by
  have hp : 0 < (t.shiftedLevel k : ℝ) := by exact_mod_cast t.shiftedLevel_pos k
  exact sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos (a.rootValue_mem i).1) hp)
    ((div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left (a.rootValue_mem i).2 pi_pos))

/-- The Weyl dimension product at the WZW parameter. -/
def qdim (a : Weight t k) : ℝ :=
  weylSineProduct (t.shiftedLevel k) a.rootValue (vacuum t k).rootValue

theorem qdim_pos (a : Weight t k) : 0 < a.qdim :=
  weylSineProduct_pos (by exact_mod_cast t.shiftedLevel_pos k) _ _
    a.rootValue_mem (vacuum t k).rootValue_mem

@[simp] theorem qdim_vacuum (t : DynkinType) (k : ℕ) : (vacuum t k).qdim = 1 :=
  Finset.prod_eq_one fun i _ => div_self ((vacuum t k).rootSine_pos i).ne'

/-- The integral exponent of `q` associated to a positive root.
In the simple-root expansion of `α`, the coefficient at `j` contributes
`dⱼ (λⱼ + 1)` times that coefficient. -/
def rootExponent (a : Weight t k) (i : t.PositiveRoot) : ℤ :=
  ∑ j, ((t.base ℝ).exists_root_eq_sum_int i).choose (t.simpleIndex ℝ j) * t.d j *
    ((a.val j : ℤ) + 1)

private theorem simple_eval (a : Weight t k) (j : Fin t.rank) :
    (t.lacing : ℝ) * (t.rootPairing ℝ).root' (t.simpleIndex ℝ j) a.shifted =
      (t.d j : ℝ) * ((a.val j : ℝ) + 1) := by
  have e := t.dynkinCoordinates_apply a.shifted j
  rw [coordinates_shifted, Int.cast_add, Int.cast_natCast, Int.cast_one,
    t.levelForm.symmetric.eq, t.levelForm_simple] at e
  rw [e, ← mul_assoc, ← Nat.cast_mul, Nat.mul_comm, Nat.div_mul_cancel (t.d_dvd_lacing j)]

theorem rootValue_simple (a : Weight t k) (j : Fin t.rank) :
    a.rootValue (t.simplePositive j) = t.d j * ((a.val j : ℝ) + 1) / t.lacing := by
  rw [eq_div_iff (by exact_mod_cast t.lacing_pos.ne'), mul_comm]
  exact a.simple_eval j

theorem cast_rootExponent (a : Weight t k) (i : t.PositiveRoot) :
    (a.rootExponent i : ℝ) = t.lacing * a.rootValue i := by
  have e := ((t.base ℝ).exists_root_eq_sum_int i).choose_spec.2.2
  rw [Finset.sum_subtype (p := (· ∈ (t.base ℝ).support)) _ (by simp) (F := inferInstance),
    ← (t.simpleIndex ℝ).sum_comp] at e
  unfold rootValue RootPairing.root'
  rw [e, map_sum, LinearMap.sum_apply, Finset.mul_sum, rootExponent, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_assoc,
    ← a.simple_eval, mul_left_comm]

/-- None of the exponents reaches the first multiple of the order of `q²`. -/
theorem rootExponent_mem (a : Weight t k) (i : t.PositiveRoot) :
    a.rootExponent i ∈ Set.Ioo (0 : ℤ) (t.lacing * (t.shiftedLevel k : ℤ)) := by
  have hp : 0 < (t.lacing : ℝ) := by exact_mod_cast t.lacing_pos
  have h := a.rootValue_mem i
  constructor
  · have hh : 0 < (a.rootExponent i : ℝ) := by
      rw [a.cast_rootExponent]
      exact mul_pos hp h.1
    exact_mod_cast hh
  · have hh : (a.rootExponent i : ℝ) < t.lacing * (t.shiftedLevel k : ℝ) := by
      rw [a.cast_rootExponent]
      exact mul_lt_mul_of_pos_left h.2 hp
    exact_mod_cast hh

/-- Unnormalized quantum integer for the exponent of a positive root. -/
def quantumFactor (a : Weight t k) (i : t.PositiveRoot) : ℂ :=
  (t.q k : ℂ) ^ a.rootExponent i - (t.q k : ℂ) ^ (-a.rootExponent i)

theorem quantumFactor_eq (a : Weight t k) (i : t.PositiveRoot) :
    a.quantumFactor i = weylQuantumFactor (t.shiftedLevel k) (a.rootValue i) := by
  have e : (a.rootExponent i : ℂ) = (t.lacing : ℂ) * (a.rootValue i : ℂ) := by
    simpa using congrArg Complex.ofReal (a.cast_rootExponent i)
  have hp : (t.lacing : ℂ) ≠ 0 := by exact_mod_cast t.lacing_pos.ne'
  have he : (a.rootExponent i : ℂ) * (π * Complex.I / ↑(t.lacing * (t.shiftedLevel k))) =
      (π * a.rootValue i / t.shiftedLevel k : ℝ) * Complex.I := by
    rw [e]
    push_cast
    field_simp
  change Complex.exp (π * Complex.I / ↑(t.lacing * (t.shiftedLevel k))) ^ a.rootExponent i -
    Complex.exp (π * Complex.I / ↑(t.lacing * (t.shiftedLevel k))) ^ (-a.rootExponent i) = _
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, Int.cast_neg, neg_mul, he,
    weylQuantumFactor, neg_mul]

/-- Specialization of the multiplicative Weyl dimension formula at the
same parameter as the Drinfeld–Jimbo algebra. -/
theorem quantumProduct_eq_qdim (a : Weight t k) :
    (∏ i, a.quantumFactor i) / (∏ i, (vacuum t k).quantumFactor i) = (a.qdim : ℂ) := by
  simp only [quantumFactor_eq]
  exact weylQuantumProduct_eq_sine _ _ _

theorem quantumFactor_ne_zero (a : Weight t k) (i : t.PositiveRoot) :
    a.quantumFactor i ≠ 0 := by
  intro h
  have e := a.quantumProduct_eq_qdim
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_div] at e
  exact a.qdim_pos.ne (Complex.ofReal_injective (by simpa using e))

end Weight

/-- In rank one the two roots are negatives of one another. In particular
there is exactly one positive root. -/
@[instance_reducible] def DynkinType.positiveRootUnique (t : DynkinType) (h : t.rank = 1) :
    Unique t.PositiveRoot where
  default := t.simplePositive ⟨0,t.rank_pos⟩
  uniq i := by
    let j := t.simplePositive ⟨0,t.rank_pos⟩
    let P := t.rootPairing ℝ
    have hlin : ¬ LinearIndependent ℝ ![P.root i, P.root j] := by
      intro hh
      have l := hh.fintype_card_le_finrank
      simp [h] at l
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) i j hlin with e | e
    · exact Subtype.ext (P.root.injective e)
    · have hi := ((Weight.vacuum t 0).rootValue_mem i).1
      have hj := ((Weight.vacuum t 0).rootValue_mem j).1
      unfold Weight.rootValue RootPairing.root' at hi hj
      rw [e, map_neg, LinearMap.neg_apply] at hi
      exact (not_lt_of_ge hj.le (neg_pos.mp hi)).elim
end CatLib.WZW
