/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Wind
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Projection

/-! # The middle columns of the exceptional center

Project the sum of columns 0, 1 and twice column 2 onto twist one using
the four coprime windings congruent to 1, 2, 3, 4 modulo five. The
normalized matrix sends that projection to a known vector. Together
with the actual induced unit this determines column 3 and the sum of
columns 9 and 10.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Modular.Datum

variable (a : Datum) (h1 : a.Column 1) (h2 : a.Column 2) (h4 : a.Column 4)

private theorem orth_column (j : Fin 7) (h : a.Column j) (i : Label) :
    ∑ k, a.S i k * col j k = 60 * (if i = twistOne j then 1 else 0) := by
  simp only [eq_comm (a := i)]
  rw [← a.orth,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have q : 60 * conj (a.S k (twistOne j)) = col j k := by
    simpa only [map_mul,map_ofNat,col,Complex.conj_ofReal] using congrArg conj (h k)
  rw [a.symm i k,← q]
  ring

include h1 h2 in
private theorem orth_probe (i : Label) :
    ∑ k, a.S i k * (probe k : ℂ) = 60 * (origin i : ℂ) := by
  simp_rw [← probe_value,mul_add,Finset.sum_add_distrib]
  change (∑ k, a.S i k * col 0 k) + (∑ k, a.S i k * col 1 k) +
    (∑ k, a.S i k * (2 * col 2 k)) = _
  simp_rw [mul_left_comm (a.S i _) 2,← Finset.mul_sum]
  rw [a.orth_column 0 a.column0,a.orth_column 1 h1,a.orth_column 2 h2]
  norm_num [origin,twistOne,mul_add]

include h1 h2 in
private theorem spin (n b : ℕ) (hn : n * b % 60 = 1) (i : Label) :
    ∑ j, a.S i j * ((a.t j ^ n)⁻¹ * (probe j : ℂ)) = a.t i ^ b * (probe i : ℂ) := by
  simp_rw [← probe_value]
  exact a.wind h1 h2 n b hn i

include h1 h2 in
private theorem projected (i : Label) :
    5 * ∑ j, a.S i (twistOne j) * (probe (twistOne j) : ℂ) =
      60 * (origin i : ℂ) + ((fifth i : ℂ) - 1) * (probe i : ℂ) := by
  have t : ∑ k, a.S i k * ((fifth k : ℂ) * (probe k : ℂ)) =
      5 * ∑ j, a.S i (twistOne j) * (probe (twistOne j) : ℂ) := by
    rw [on_twist_one _ (fun j hj => by simp [fifth,hj]),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e := (show ∀ k, twistExponent (twistOne k) = 0 by decide) j
    simp only [fifth,e,ite_true,Int.cast_ofNat]
    ring
  rw [← t,← (fifth_filter a.prim i).2]
  have f (k : Label) :
      (fifth k : ℂ) * (probe k : ℂ) =
        (1 + (a.t k ^ 1)⁻¹ + (a.t k ^ 59)⁻¹ + (a.t k ^ 17)⁻¹ + (a.t k ^ 43)⁻¹) * (probe k : ℂ) :=
    (fifth_filter a.prim k).1.symm
  simp_rw [f,add_mul,one_mul,mul_add,Finset.sum_add_distrib]
  rw [a.orth_probe h1 h2,a.spin h1 h2 1 1 (by decide),a.spin h1 h2 59 59 (by decide),
    a.spin h1 h2 17 53 (by decide),a.spin h1 h2 43 7 (by decide)]
  unfold Datum.t
  ring

include h1 h2 h4 in
theorem middle_of_fixed (v : Label → ℕ) (unit : v 0 = 1)
    (supp : ∀ i, twistExponent i ≠ 0 → v i = 0)
    (fixed : ∀ i, ∑ j, a.S i j * v j = (v i : ℂ))
    (rank : dualRank v = 24 ∨ dualRank v = 7) :
    a.Column 3 ∧ ∀ i, 60 * (a.S i 9 + a.S i 10) = col 5 i + col 6 i := by
  have q (i : Label) :
      ∑ j, 60 * a.S i (twistOne j) * v (twistOne j) = 60 * (v i : ℂ) := by
    rw [← fixed i,on_twist_one (fun j => a.S i j * v j) (fun j hj => by simp [supp j hj]),
      Finset.mul_sum]
    simp only [mul_assoc]
  have vr : IsFixed v := by
    apply three_rows v unit supp
    intro i hi
    have hh : a.Column ⟨i.val,by omega⟩ := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact a.column0
      · exact h1
      · exact h2
    have eq : twistOne ⟨i.val,by omega⟩ = i := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
    rw [← q i]
    refine Finset.sum_congr rfl fun j _ => ?_
    have key : scaledS i j = scaledS (twistOne j) ⟨i.val,by omega⟩ := by
      have s := (show ∀ k j : Fin 7, scaledSKey (twistOne k) j = scaledSKey (twistOne j) k by
        decide +kernel) ⟨i.val,by omega⟩ j
      rw [eq] at s
      simp only [scaledS,s]
    have u := hh (twistOne j)
    rw [eq,a.symm] at u
    rw [u,key]
    rfl
  have result (i : Label) :
      60 * a.S i 3 = col 3 i ∧ 60 * (a.S i 9 + a.S i 10) = col 5 i + col 6 i := by
    let d (j : Fin 7) := 60 * a.S i (twistOne j) - col j i
    have test : ∑ j, d j * v (twistOne j) = 0 := by
      simp only [d,sub_mul,Finset.sum_sub_distrib,q]
      apply sub_eq_zero.mpr
      simpa only [col,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
        using congrArg Complex.ofReal (vr.row i).symm
    have test' : ∑ j, d j * probe (twistOne j) = 0 := by
      simp only [d,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
      apply sub_eq_zero.mpr
      apply mul_left_cancel₀ (show (5 : ℂ) ≠ 0 by norm_num)
      rw [mul_left_comm (5 : ℂ) 60,a.projected h1 h2]
      exact (projection_value i).symm
    obtain ⟨s,t⟩ := separate vr rank d (sub_eq_zero.mpr (a.column0 i)) (sub_eq_zero.mpr (h1 i))
      (sub_eq_zero.mpr (h2 i)) (sub_eq_zero.mpr (h4 i)) test test'
    refine ⟨sub_eq_zero.mp s,?_⟩
    change 60 * a.S i 9 - col 5 i + (60 * a.S i 10 - col 6 i) = 0 at t
    linear_combination t
  exact ⟨fun i => (result i).1,fun i => (result i).2⟩

end Modular.Datum
attribute [local instance] centerRigid fusionCategory_center
namespace HeckeSpectrum
open FusionCenter.Restriction
variable {D : Type*} [Category* D] [FusionCategory ℂ D] (h : HeckeSpectrum D)

/-- In either base rank the actual vacuum vector supplies the second
independent test for the middle columns. -/
theorem middle (rank : Nat.card (SimpleClass D) = 24 ∨ Nat.card (SimpleClass D) = 7)
    (h1 : h.datum.Column 1) (h2 : h.datum.Column 2) (h4 : h.datum.Column 4) :
    h.datum.Column 3 ∧ ∀ i, 60 * (h.datum.S i 9 + h.datum.S i 10) =
      Modular.col 5 i + Modular.col 6 i := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  let R := ribbonCenterOfSpherical ℂ h.p h.spherical
  let v (i : Fin 29) := FusionCenter.Restriction.vacuum (h.e i)
  apply h.datum.middle_of_fixed h1 h2 h4 v
  · rw [show v 0 = FusionCenter.Restriction.vacuum (h.e 0) from rfl,h.unit,vacuum_unit]
  · intro i hi
    by_contra nz
    have t : h.z ^ twistExponent i * v i = (v i : ℂ) := by
      rw [← h.twists]
      exact twist_fixed h.p R (centerBraidingTwist_induced h.p) (h.e i)
    have root := mul_right_cancel₀ (show (v i : ℂ) ≠ 0 by exact_mod_cast nz)
      (t.trans (one_mul _).symm)
    have lt : ∀ i, twistExponent i < 60 := by decide
    exact hi (Nat.eq_zero_of_dvd_of_lt ((h.prim.pow_eq_one_iff_dvd _).mp root) (lt i))
  · intro i
    exact (Equiv.sum_comp h.e (fun k => sphericalS h.p h.spherical (h.e i) k * FusionCenter.Restriction.vacuum k)).trans
      (s_fixed h.p h.spherical R (centerBraidingTwist_induced h.p) (h.e i))
  · have eq : dualRank v = Nat.card (SimpleClass D) :=
      (Equiv.sum_comp h.e (fun b => FusionCenter.Restriction.vacuum b * FusionCenter.Restriction.vacuum b)).trans vacuum_norm
    rwa [eq]

end HeckeSpectrum
end CatLib.MoritaClassification
