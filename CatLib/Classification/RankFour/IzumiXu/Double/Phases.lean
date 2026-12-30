/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:05:58 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.DualForms

/-! # Numbering and cyclotomic coefficients for the four-slot equations -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Ninth
abbrev Slot := Group × Copy
abbrev Address := Group × Copy × Copy × Copy × Copy

/-- Variables 0 and 1 are the unit and the inverse vacuum.
The remaining 48 are the four-slot coefficients in lexicographic order. -/
def variableAt (u : Address) : ℕ :=
  2 + (16 * u.1.val + 8 * u.2.1.val + 4 * u.2.2.1.val +
    2 * u.2.2.2.1.val + u.2.2.2.2.val)

def unpack (n : ℕ) : Address :=
  (⟨n / 16 % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨n / 8 % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨n / 4 % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨n / 2 % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨n % 2, Nat.mod_lt _ (by decide)⟩)

theorem unpack_variable : ∀ u : Address, unpack (variableAt u - 2) = u := by
  decide +kernel

def coeff (R : Data) (u : Address) :=
  (vac R)⁻¹ * S.reducedCore R coord u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

def point (R : Data) (i : ℕ) : ℂ :=
  if i = 0 then 1 else if i = 1 then (vac R)⁻¹ else coeff R (unpack (i-2))

theorem point_variable (R : Data) (u : Address) : point R (variableAt u) = coeff R u := by
  have p : 2 ≤ variableAt u := Nat.le_add_right _ _
  rw [point,ite_eq_right (by omega),ite_eq_right (by omega),unpack_variable]

namespace Choice
variable (c : Choice)

def W (a : Group) (i j : Slot) : Coeff :=
  if i.1 + a + j.1 = 0 ∧ c.mate i.2 = j.2 then
    const (c.weight i.2) ⊛ third (exponent c.paired (i.1 + a) i.2)
  else 0

def V (a : Group) (i j : Slot) : Coeff :=
  if c.mate i.2 = j.2 then
    third ((i.1 - a) * -j.1) ⊛ c.dual i.2
  else 0

def J (i j : Slot) : Coeff :=
  if i.2 = j.2 then
    third ((-i.1)*j.1 - exponent c.paired j.1 i.2) ⊛ c.turn i.2
  else 0

def Z (i j k l : Slot) : Coeff :=
  if i.1 + j.1 = l.1 then third ((-k.1)*l.1 + exponent c.paired (-j.1) i.2)
  else 0

end Choice

def address (i j k l : Slot) : ℕ :=
  variableAt (k.1-j.1,i.2,j.2,k.2,l.2)

namespace Positioned
variable {R : Data} {c : Choice} {η : ℂ} (h : Positioned R c η)
include h

theorem W_value (a : Group) (i j : Slot) :
    value (zeta R) η (c.W a i j) = S.cap R a (coord i) (coord j) := by
  change _ = NearGroup.block coord (S.cap R a) i.1 j.1 i.2 j.2
  rw [h.cap_block h.vac]
  change _ = (if i.1 + a + j.1 = 0 then act R (i.1+a) * cap R else 0) i.2 j.2
  rw [act_formula h.toStandard h.diagonal,action,Choice.W]
  by_cases p : i.1 + a + j.1 = 0
  · rw [ite_eq_left p,diagonal_mul,h.cap_entry]
    by_cases q : c.mate i.2 = j.2 <;>
      simp [p,q,value_times h.roots,value_third h.roots,mul_comm]
  · simp [p]

theorem V_value (a : Group) (i j : Slot) :
    value (zeta R) η (c.V a i j) = 3 * (vac R)⁻¹ * S.cup R a (coord i) (coord j) := by
  change _ = _ * NearGroup.block coord (S.cup R a) i.1 j.1 i.2 j.2
  rw [h.cup_block h.vac,Matrix.smul_apply,smul_eq_mul,h.pair]
  change _ = 3 * (vac R)⁻¹ * (phase (zeta R) _ * cup R i.2 j.2)
  rw [mul_left_comm,h.cup_entry,Choice.V]
  split <;> simp [value_times h.roots,value_third h.roots]

theorem Z_value (i j k l : Slot) :
    value (zeta R) η (c.Z i j k l) * point R (address i j k l) =
      (vac R)⁻¹ * S.core R (coord i) (coord j) (coord k) (coord l) := by
  rcases i with ⟨i,d⟩
  rcases j with ⟨j,e⟩
  rcases k with ⟨k,f⟩
  rcases l with ⟨l,p⟩
  rw [h.core_block,h.pair]
  have t : (shape .six).phaseAction R coord (-j) = action (zeta R) c.paired (-j) :=
    act_formula h.toStandard h.diagonal (-j)
  rw [t,action,Choice.Z,address,point_variable,coeff]
  by_cases q : i + j = l
  · simp [q,diagonal_apply,value_third h.roots,h.cubic.phase_add]
    ring
  · simp [q]

theorem J_value (i j : Slot) :
    value (zeta R) η (c.J i j) = 3 * S.rotation R 0 (coord i) (coord j) := by
  change _ = 3 * NearGroup.block coord (S.rotation R 0) i.1 j.1 i.2 j.2
  rw [h.rotation_translate h.vac,Matrix.smul_apply,smul_eq_mul,h.pair,mul_neg,← neg_mul]
  have q := h.rotation_corner h.vac j.1
  change act R j.1 * NearGroup.block coord (S.rotation R 0) 0 j.1 = rot R at q
  rw [act_formula h.toStandard h.diagonal,action,h.turn,Choice.rotation] at q
  have e := congrFun (congrFun q i.2) j.2
  rw [diagonal_mul,diagonal_apply] at e
  change _ = 3 * (phase (zeta R) _ * NearGroup.block coord (S.rotation R 0) 0 j.1 i.2 j.2)
  apply mul_right_cancel₀ (h.roots.cubic.phase_ne (exponent c.paired j.1 i.2))
  rw [Choice.J,mul_assoc,mul_assoc,mul_comm (NearGroup.block coord (S.rotation R 0) 0 j.1 i.2 j.2),e]
  split
  · rw [value_times h.roots,value_third h.roots,c.value_turn h.roots,
      mul_right_comm,← h.roots.cubic.phase_add,sub_add_cancel]
    rw [mul_left_comm]
    rfl
  · simp

end Positioned

end CatLib.IzumiXu.Classification.Double
