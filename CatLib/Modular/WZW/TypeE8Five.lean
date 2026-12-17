/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:14:48 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Phase
public import CatLib.Modular.CyclotomicFactors

/-! # The two four-column minors of a five-candidate E₈ row

The four coordinates are one, the relative twist, its inverse
and the adjoint character. We remove the constant term 8 and
scale the last two coordinates by q³⁰ and q⁴⁰ respectively.
This clears all negative exponents.
-/

@[expose] public section
namespace CatLib.WZW.TypeE8
open DynkinType CyclotomicCheck
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure Five where
  source : Fin 8 → ℕ
  idx : Fin 5 → Fin 120
  num : List ℕ
  den : List ℕ
  extra : ℕ

namespace Five
variable (T : Five)

def target (i : Fin 5) (j : Fin 8) : ℕ := ((T.source j : ℤ) + eps (T.idx i) j).toNat
def gap (i : Fin 5) : ℕ := (position T.source 0 - position T.source (T.idx i)).toNat
def roots (i : Fin 5) : List ℕ := List.ofFn (fun j => (position (T.target i) j).toNat)

structure Valid : Prop where
  top : T.idx 0 = 0
  degree : ∀ i j, (T.target i j : ℤ) = T.source j + eps (T.idx i) j
  gap_eq : ∀ i, (T.gap i : ℤ) = position T.source 0 - position T.source (T.idx i)
  bound : ∀ i, T.gap i ≤ 30
  distinct : ∀ i j, T.gap i = T.gap j → i = j
  small : ∀ i j, 0 ≤ position (T.target i) j ∧ position (T.target i) j ≤ 40
  perm : (T.roots 3 ++ T.den).Perm (T.roots 4 ++ T.num)
  balance : T.num.sum = T.den.sum + 2 * T.extra

def probeCoeffs : List ℕ → Coeff
  | [] => []
  | n :: ns => plus (plus (mono (40+n)) (mono (40-n))) (probeCoeffs ns)

def r (i : Fin 5) := mono (T.gap i)
def s (i : Fin 5) := mono (30 - T.gap i)
def p (i : Fin 5) := probeCoeffs (T.roots i)

def wedge (f g : Fin 5 → Coeff) : Coeff :=
  diff (times (diff (f 1) (f 0)) (diff (g 2) (g 0)))
    (times (diff (f 2) (f 0)) (diff (g 1) (g 0)))

def minor (i : Fin 5) : Coeff :=
  diff (diff
    (times (wedge T.r T.s) (diff (T.p i) (T.p 0)))
    (times (wedge T.p T.s) (diff (T.r i) (T.r 0))))
    (times (wedge T.r T.p) (diff (T.s i) (T.s 0)))

def combined : Coeff :=
  plus (bins T.num (T.minor 3)) (shift T.extra (bins T.den (T.minor 4)))

noncomputable section

structure Regular (q : ℂ) : Prop where
  third : ev q (T.minor 3) ≠ 0
  fourth : ev q (T.minor 4) ≠ 0
  both : ev q T.combined ≠ 0

variable {k : ℕ}

theorem ratio_eq (h : T.Valid) (k : ℕ) (i : Fin 5) :
    letter k T.source 0 / letter k T.source (T.idx i) = ev (v k) (T.r i) := by
  rw [r,ev_mono,← zpow_natCast,h.gap_eq,letter_eq,letter_eq,zpow_sub₀ (v_ne_zero k)]

theorem inv_eq (h : T.Valid) (k : ℕ) (i : Fin 5) :
    v k ^ 30 * (ev (v k) (T.r i))⁻¹ = ev (v k) (T.s i) := by
  rw [r,s,ev_mono,ev_mono,pow_sub₀ _ (v_ne_zero _) (h.bound _)]

theorem ev_probe (q : ℂ) (ns : List ℕ) :
    ev q (probeCoeffs ns) = (ns.map (fun n => q^(40+n) + q^(40-n))).sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [probeCoeffs,ev_plus,ev_plus,ev_mono,ev_mono,ih,List.map_cons,List.sum_cons]

theorem probe_eq (h : T.Valid) (k : ℕ) (i : Fin 5) :
    v k ^ 40 * (∑ j, y k (T.target i) j) = ev (v k) (T.p i) := by
  rw [p,roots,ev_probe,List.map_ofFn,List.sum_ofFn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hl,hu⟩ := h.small i j
  simp only [Function.comp_apply,y,letter_eq,mul_add]
  rw [← zpow_natCast,← zpow_add₀ (v_ne_zero _),← zpow_neg,← zpow_add₀ (v_ne_zero _)]
  congr 1 <;> rw [← zpow_natCast] <;> congr 1 <;> omega

end
end Five
end CatLib.WZW.TypeE8
