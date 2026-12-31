/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:47:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootDirections

/-! # High contact in the nontransverse directions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open MvPolynomial IsLocalRing

variable {k F E J : Type} [Field k] [Field F] [Field E] [Algebra k E] [Algebra F E]
    {V : ValuationSubring E} {t : E} {p m n : ℕ} {x : J → k} {v : J → E} {j : J}

variable {B : MvPolynomial J k} {u : E} {r : ℕ}

def slope (p n : ℕ) (j : J) (u t : E) (i : J) := if i = j then u else (t^(n+1))^p

def arc (p n : ℕ) (j : J) (u t : E) (x c : J → k) (i : J) :=
  algebraMap k E (x i) + algebraMap k E (c i) * slope p n j u t i

variable (h : Line k F V t) (g : Direction F V t m j x u r) {c : J → k}
    (nc : ∀ i, c i ≠ 0) [Fact p.Prime]

include h g nc

theorem centered : Center x V (arc p n j u t x c) := by
  intro i
  rw [arc,add_sub_cancel_left,map_mul,h.constant (nc i),one_mul]
  unfold slope
  split
  · exact g.parameter.small
  rw [map_pow,map_pow,← pow_mul]
  exact pow_lt_one₀ zero_le h.parameter.small
    (mul_ne_zero (Nat.succ_ne_zero _) (Fact.out : p.Prime).ne_zero)

omit [Fact p.Prime] in
theorem leading_parameter : Parameter V (algebraMap k E (c j) * u) :=
  ⟨mul_ne_zero ((map_ne_zero_iff _ (algebraMap k E).injective).mpr (nc j)) g.parameter.ne,
    by rw [map_mul,h.constant (nc j),one_mul]; exact g.parameter.small⟩

theorem contact (zero : aeval x B = 0)
    (test : (∀ i, x i ≠ 0) ∨ ∃ i, x i = 0 ∧ X i ∣ B) :
    ∃ y, V.valuation y < 1 ∧ aeval (arc p n j u t x c) B =
      y * scale (algebraMap k E (c j) * u) r p ^ n := by
  let w := arc p n j u t x c
  have ctr : Center x V w := centered h g nc
  unfold scale
  split_ifs with ne
  · simp only [one_pow,mul_one]
    exact ⟨_,(ctr.evaluate h.constants B).2.mpr zero,rfl⟩
  obtain ⟨nj,eq,nt⟩ := g.case_ne ne
  subst u
  obtain ⟨i,xi,P,rfl⟩ := test.resolve_left nt
  have u0 := (ctr.evaluate h.constants P).1
  have e : w i = algebraMap k E (c i) * (t^(n+1))^p := by
    simp [w,arc,slope,xi,show i ≠ j from fun e => nj (e ▸ xi)]
  let a := algebraMap k E (c j) * t
  have na : a ≠ 0 := (leading_parameter h g nc).ne
  have small : V.valuation (aeval w (X i * P)) < V.valuation ((a^p)^n) := by
    rw [map_mul,aeval_X,e,map_mul,map_mul,h.constant (nc i),one_mul,map_pow,map_pow]
    apply lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr u0))
    unfold a
    rw [map_pow,map_pow,map_mul,h.constant (nc j),one_mul,pow_succ,mul_pow]
    rw [← pow_mul,mul_comm n p,pow_mul]
    exact mul_lt_of_lt_one_right (pow_pos (pow_pos h.parameter.pos _) _)
      (pow_lt_one₀ zero_le h.parameter.small (Fact.out : p.Prime).ne_zero)
  have d := pow_ne_zero n (pow_ne_zero p na)
  refine ⟨aeval w (X i * P) / (a^p)^n,?_,(div_mul_cancel₀ _ d).symm⟩
  rw [map_div₀,div_lt_one₀ (V.valuation.pos_iff.mpr d)]
  exact small

end Axis

end CatLib.Frobenius.External.Companion.Specialization
