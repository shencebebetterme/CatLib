/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:58 +08:00
-/
module

public import CatLib.Modular.WZW.TypeAOrbit
public import CatLib.Modular.WZW.TypeAPhase
public import CatLib.Modular.WZW.AlcoveCharacter

/-! # Exterior probes separate the summands of a vector product

The generating polynomial of the actual exterior probes factors into
linear terms indexed by vector letters. At a suitably chosen argument
it vanishes on every other shift, including shifts onto the affine wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open DynkinType Finset AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "J" => Fin (n+1)

theorem subset_phase (k : ℕ) (b : Fin n → ℕ) (s : Finset J) :
    (T).probePhase k b (subsetWeight hn s) = ∏ j ∈ s, letter hn k b j := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (T).dynkinCoordinates.symm 0 = 0 := by
      have e := (T).lattice_add 0 0
      rw [add_zero] at e
      exact (add_left_cancel (e.symm.trans (add_zero _).symm))
    rw [subsetWeight, subsetDegree, sum_empty, h, prod_empty]
    exact map_one (weightExponential (T).levelForm.form ((T).shiftedLevel k) ((T).shiftWeight b))
  | @insert j s hj ih =>
    rw [prod_insert hj, ← ih, subsetWeight, subsetDegree, sum_insert hj, (T).lattice_add]
    exact map_mul (weightExponential (T).levelForm.form ((T).shiftedLevel k) ((T).shiftWeight b))
      (Multiplicative.ofAdd ((T).dynkinCoordinates.symm (eps j)))
      (Multiplicative.ofAdd (subsetWeight hn s))

theorem exterior_probe {r : ℕ} (hr : r ≤ n+1) (b : Fin n → ℕ) :
    (T).probeValue k (exterior hn hk r).integrableModule b =
      ∑ s : {s : Finset J // s.card = r}, ∏ j ∈ s.val, letter hn k b j := by
  let a := exterior hn hk r
  let ha := exterior_minuscule hn hk r
  let : Fintype a.integrableModule.obj.Index := a.alcoveFintype
  let : Fintype (a.simpleModule a.realizable).Index := a.alcoveFintype
  let : Fintype (exterior hn hk r).Orbit := a.orbitFintype
  let : Fintype (a.minusculeModule ha).Index := a.orbitFintype
  rw [(T).probeValue_eq]
  refine (Weight.sum_degree_iso (a.simpleIsoMinuscule a.realizable ha)
    (fun d => (T).probePhase k b ((T).dynkinCoordinates.symm d))).trans ?_
  symm
  refine Fintype.sum_equiv (exteriorEquiv hn hk hr) _ _ fun s => ?_
  change _ = (T).probePhase k b ((T).dynkinCoordinates.symm
    ((T).dynkinCoordinates (subsetWeight hn s.val)))
  rw [Equiv.symm_apply_apply, subset_phase]

theorem exterior_generating (b : Fin n → ℕ) (z : ℂ) :
    ∑ r : Fin (n+2), z ^ r.val * (T).probeValue k (exterior hn hk r.val).integrableModule b =
      ∏ j : J, (1 + z * letter hn k b j) := by
  let size (s : Finset J) : Fin (n+2) :=
    ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩
  rw [prod_one_add, powerset_univ, ← sum_fiberwise univ size]
  refine sum_congr rfl fun r _ => ?_
  rw [exterior_probe hn hk (Nat.le_of_lt_succ r.isLt), mul_sum,
    sum_subtype _ (p := fun s : Finset J => s.card = r.val) (by simp [size,Fin.ext_iff])]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, s.property]

def evalPoint (a : Weight (T) k) (i : J) : ℂ := -(u hn k * letter hn k a.val i)⁻¹

def selector (a : Weight (T) k) (i : J) (b : Fin n → ℕ) : ℂ :=
  ∏ j : J, (1 + evalPoint hn a i * letter hn k b j)

theorem selector_sum (a : Weight (T) k) (i : J) (b : Fin n → ℕ) :
    selector hn a i b = ∑ r : Fin (n+2), evalPoint hn a i ^ r.val *
      (T).probeValue k (exterior hn hk r.val).integrableModule b :=
  (exterior_generating hn hk b _).symm

theorem selector_shift (a : Weight (T) k) {m : ℕ} (b : Weight (T) m) (i j : J)
    (e : b.degree = a.degree + eps j) : selector hn a i b.val ≠ 0 ↔ i = j := by
  have hu := u_ne_zero hn k
  have hl := letter_ne_zero hn k a.val i
  have ht := mul_ne_zero hu hl
  rw [selector, prod_ne_zero_iff]
  constructor
  · intro h
    by_contra ne
    apply h i (mem_univ _)
    rw [letter_shift hn k a.val b.val j e, ite_eq_right ne, mul_one, evalPoint, neg_mul,
      inv_mul_cancel₀ ht, add_neg_cancel]
  · rintro rfl l _
    rw [letter_shift hn k a.val b.val i e, evalPoint, neg_mul, ← sub_eq_add_neg,
      sub_ne_zero, ne_comm, Ne, inv_mul_eq_iff_eq_mul₀ ht, mul_one]
    by_cases he : l = i
    · rw [ite_eq_left he, he]
      exact fun h => v_ne_one hn k (mul_left_cancel₀ ht (h.trans (mul_one _).symm))
    rw [ite_eq_right he, mul_one]
    exact fun h => he (letter_injective hn k a (mul_left_cancel₀ hu h))

end CatLib.WZW.TypeA
