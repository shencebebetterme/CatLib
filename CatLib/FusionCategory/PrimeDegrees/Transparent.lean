/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:58:02 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.SquareDivisors

/-! # Tannakian subcategories forced by two-prime simple dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C] {p : ℕ}
open FusionCenter

variable (int : IsIntegralFusion (C := C) k)
  (tr : ∀ i : SimpleClass C, IsTensorInvertible i.rep → ∀ Y, Centralizes i.rep Y)
  (no : ¬ HasNontrivialTannakianSubcategory k C)

include no in
theorem small_symmetric [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    (sym : S ≤ S.centralizer) : S.fpDim ≤ 2 := by
  obtain ⟨E,_,t,le,_⟩ := largest_even S sym
  have h : E.fpDim ≤ 1 := not_lt.mp (fun lt => no (t.nontrivial lt))
  linarith

include int tr no in
theorem no_odd_power {a : ℕ} (hp : p.Prime) (odd : 2 < p) (pos : 0 < a)
    (i : SimpleClass C) (dim : fusionFPDim k i.rep = (p^a : ℕ)) : False := by
  let := SimpleClass.fintype k C
  let Z := (⊤ : ClosedSimpleClasses k C).centralizer
  have sym : Z ≤ Z.centralizer := centralizer_antitone le_top
  have le := small_symmetric no Z sym
  have ne : Z ≠ ClosedSimpleClasses.trivial k := by
    intro eq
    have nd : IsMugerNondegenerate C := (isMugerNondegenerate_iff_centralizer_top k).mpr eq
    obtain ⟨S,big,s⟩ := exists_symmetric_of_prime_power_simple_of_charZero k nd int hp pos i dim
    have small := small_symmetric no S s
    have sub : S ≤ invertibles k C := S.pointed_iff_le_invertibles.mp
      ((S.integral_of_ambient int).pointed_of_small (small.trans_lt (by norm_num)))
    apply big.not_ge
    rw [← eq]
    exact fun j hj X _ => tr j (sub hj) X
  have gt := strictMono_fpDim (lt_of_le_of_ne Z.trivial_le (Ne.symm ne))
  rw [fpDim_trivial] at gt
  obtain ⟨n,_,d⟩ := (Z.integral_of_ambient int).globalFPDim_nat
  change Z.fpDim = n at d
  rw [d] at gt le
  have two : Z.fpDim = 2 := by
    have lo : 1 < n := by exact_mod_cast gt
    have hi : n ≤ 2 := by exact_mod_cast le
    rw [d,show n = 2 by omega]; norm_num
  unfold Z at two
  rw [centralizer,property_top] at two
  obtain ⟨s⟩ := (show Nonempty (SuperCenter k C) from
    (slight_or_tannakian_of_center_two (k := k) (C := C) two).resolve_right no)
  exact no (s.exists_tannakian_of_prime_power_of_charZero int hp odd pos i dim)

include tr no in
theorem no_common [Fintype (SimpleClass C)] (np : ¬ IsPointedTensorCategory (C := C))
    (hp : p.Prime) (d : SimpleClass C → ℕ) (hd : ∀ i, fusionFPDim k i.rep = d i) :
    ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep ∧ ¬ p ∣ d i := by
  by_contra! common
  have ex : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
    by_contra! t
    exact np (fun X _ => (t (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X))
  obtain ⟨i,hi⟩ := ex
  let T := leftStabilizer k i.rep
  have t : T.Tannakian := tannakian_of_stabilizer T (fun j hj Y _ => tr j hj.1 Y) i
    (fun j hj => tr j hj.1 _) (fun _ h => h.2)
  have gt := strictMono_fpDim (bot_lt_iff_ne_bot.mpr (stabilizer_of_common hp d hd common hi))
  rw [bottom_eq_trivial,fpDim_trivial] at gt
  exact no (t.nontrivial gt)

include int tr no in
theorem pointed_of_support {q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (sup : Supported k C (p^a*q^b)) : IsPointedTensorCategory (C := C) := by
  let := SimpleClass.fintype k C
  by_contra np
  choose d _ hd using fun i => int.exists_pos_nat i
  have aux {r s u v : ℕ} (hr : r.Prime) (hs : s.Prime)
      (h : Supported k C (r^u*s^v)) : s = 2 := by
    obtain ⟨i,ni,nd⟩ := no_common tr no np hr d hd
    obtain ⟨e,_,eq⟩ := (Nat.dvd_prime_pow hs).mp
      (((hr.coprime_iff_not_dvd.mpr nd).symm.pow_right u).dvd_of_dvd_mul_left (h i _ (hd i)))
    have pos : 0 < e := Nat.pos_of_ne_zero (fun z => ni
      (tensorInvertible_of_fusionFPDim_sq k i (by rw [hd,eq,z,pow_zero,Nat.cast_one,one_pow])))
    exact le_antisymm (not_lt.mp fun lt => no_odd_power int tr no hs lt pos i
      (by rw [hd,eq])) hs.two_le
  have hq' := aux hp hq sup
  have hp' := aux hq hp (u := b) (v := a) (by rw [mul_comm]; exact sup)
  subst p q
  obtain ⟨i,ni,nd⟩ := no_common tr no np Nat.prime_two d hd
  rw [← pow_add] at sup
  obtain ⟨e,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (sup i _ (hd i))
  have pos : e ≠ 0 := fun z => ni
    (tensorInvertible_of_fusionFPDim_sq k i (by rw [hd,eq,z,pow_zero,Nat.cast_one,one_pow]))
  exact nd (eq.symm ▸ dvd_pow_self _ pos)

end CatLib.PrimeDegrees
