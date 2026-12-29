/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:41:24 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Orbit
public import CatLib.Classification.RankFive.Characters

/-!
# Orthogonality of the three positive rows

The orbit coordinates carry the diagonal form with weights `2,2,1`.
We use real coordinates for the two conjugate rows and integral
coordinates for the fixed row. These are the rows in S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §10, p. 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

theorem exists_orbit (pu : IsPseudoUnitary C) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Nonempty (Orbit o) := by
  let := Fintype.ofEquiv _ (rowEquiv o.rank)
  exact o.orbit (row_card o.rank) pu.codegree_object irr

theorem entry_real {χ : R} (h : o.Positive χ) (i : Fin 5) :
    ((o.entry χ i).re : ℂ) = o.entry χ i := by
  apply Complex.conj_eq_iff_re.mp
  rw [entry,← character_dual_eq_conjugate,← GrothendieckRing.of_iso (fusionDualClassRepIso ℂ _),
    ← o.dual_label]
  change o.entry χ (dual o.parameters.dualSwap i) = o.entry χ i
  cases s : o.parameters.dualSwap
  · rfl
  · fin_cases i <;> simp [dual,o.entry_pair h]

theorem orthogonal_to_perron {χ : R} (h : o.Positive χ) (ne : χ ≠ (d)) :
    2 + 2 * o.entry χ 3 * (o.w : ℂ) + o.entry χ 2 * (o.z : ℂ) = 0 := by
  have t := Codegree.cross_character χ (d)
  rw [ite_eq_right ne,← Equiv.sum_comp o.label] at t
  change ∑ i, o.entry χ i * conj (o.entry (d) i) = 0 at t
  rw [Fin.sum_univ_five,o.entry_unit,o.entry_unit,show o.entry χ 1 = 1 from h,
    show o.entry (d) 1 = 1 from o.positive_perron,o.entry_pair h,
    o.entry_pair o.positive_perron,o.entry_perron,o.entry_perron] at t
  rw [Complex.conj_ofReal,Complex.conj_ofReal,map_one] at t
  unfold w z
  linear_combination t

namespace Orbit
variable {o : InvolutionOrbit C} (q : Orbit o)

/-- Galois conjugate of the common dimension of the moving pair. -/
def otherW : ℝ := (q.σ (o.w : ℂ)).re

/-- Galois conjugate of the dimension of the fixed object. -/
def otherZ : ℝ := (q.σ (o.z : ℂ)).re

/-- Galois conjugate of the global dimension. -/
def otherD : ℝ := 2 + 2 * q.otherW ^ 2 + q.otherZ ^ 2

omit [Fintype (SimpleClass C)] in
theorem otherD_pos : 0 < q.otherD := by unfold otherD; positivity

omit [Fintype (SimpleClass C)] in
theorem other_pos : o.Positive (twist q.σ (d)) :=
  (o.positive_twist _ _).mpr o.positive_perron

theorem cast_otherW : (q.otherW : ℂ) = q.σ (o.w : ℂ) := by
  have e : o.entry (twist q.σ (d)) 3 = q.σ (o.w : ℂ) := congrArg q.σ (o.entry_perron 3)
  simpa only [otherW,e] using o.entry_real q.other_pos 3

theorem cast_otherZ : (q.otherZ : ℂ) = q.σ (o.z : ℂ) := by
  have e : o.entry (twist q.σ (d)) 2 = q.σ (o.z : ℂ) := congrArg q.σ (o.entry_perron 2)
  simpa only [otherZ,e] using o.entry_real q.other_pos 2

theorem cast_otherD : (q.otherD : ℂ) = q.σ (D : ℂ) := by
  have h : D = 2 + o.z ^ 2 + 2 * o.w ^ 2 := o.total
  rw [h,otherD]
  push_cast
  rw [q.cast_otherW,q.cast_otherZ]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  ring

theorem otherD_ne : q.otherD ≠ D := fun e =>
  q.move (q.cast_otherD.symm.trans (congrArg Complex.ofReal e))

theorem orth : 2 + 2 * (q.u : ℝ) * o.w + q.v * o.z = 0 := by
  have t := o.orthogonal_to_perron q.pos q.ne
  rw [q.entry_u,q.entry_v] at t
  exact_mod_cast t

theorem other_orth : 2 + 2 * (q.u : ℝ) * q.otherW + q.v * q.otherZ = 0 := by
  have t := o.orthogonal_to_perron q.pos q.ne
  rw [q.entry_u,q.entry_v] at t
  have v := congrArg q.σ t
  simp only [map_add,map_mul,map_ofNat,map_intCast,map_zero,← q.cast_otherW,← q.cast_otherZ] at v
  exact_mod_cast v

theorem other_entry_w : o.entry (twist q.σ (d)) 3 = (q.otherW : ℂ) :=
  (congrArg q.σ (o.entry_perron 3)).trans q.cast_otherW.symm

theorem other_entry_z : o.entry (twist q.σ (d)) 2 = (q.otherZ : ℂ) :=
  (congrArg q.σ (o.entry_perron 2)).trans q.cast_otherZ.symm

theorem linear_relation {a b c : ℝ}
    (x : a + b * o.w + c * o.z = 0)
    (y : a + b * q.otherW + c * q.otherZ = 0)
    (z : a + b * q.u + c * q.v = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let V : Fin 3 → R := ![(d),twist q.σ (d),q.χ]
  have inj : Function.Injective V := by
    have n := q.second
    have m := q.ne
    have e := q.ne'
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [V] at h ⊢ <;> grind only
  have pos (i) : o.Positive (V i) := by
    fin_cases i
    · exact o.positive_perron
    · exact q.other_pos
    · exact q.pos
  have rel (i) : (a : ℂ) + b * o.entry (V i) 3 + c * o.entry (V i) 2 = 0 := by
    fin_cases i <;> simp [V]
    · rw [o.entry_perron,o.entry_perron]
      exact_mod_cast x
    · rw [q.other_entry_w,q.other_entry_z]
      exact_mod_cast y
    · rw [q.entry_u,q.entry_v]
      exact_mod_cast z
  simpa using o.positive_linear_relation V inj pos rel

theorem pair_orth : 2 + 2 * q.otherW * o.w + q.otherZ * o.z = 0 := by
  have t := o.orthogonal_to_perron q.other_pos q.second
  rw [q.other_entry_w,q.other_entry_z] at t
  exact_mod_cast t

/-- Orthogonality of columns, restricted to the three positive rows. -/
theorem column_moments :
    1 / D + 1 / q.otherD + 1 / (q.f : ℝ) = 1 / 2 ∧
    o.w / D + q.otherW / q.otherD + q.u / (q.f : ℝ) = 0 ∧
    o.z / D + q.otherZ / q.otherD + q.v / (q.f : ℝ) = 0 := by
  let x : ℝ := 1 / D
  let y : ℝ := 1 / q.otherD
  let t : ℝ := 1 / q.f
  have dx : (2 + o.z ^ 2 + 2 * o.w ^ 2) * x = 1 := by
    change (2 + fusionFPDim ℂ (o.label 2).rep ^ 2 +
      2 * fusionFPDim ℂ (o.label 3).rep ^ 2) * x = 1
    rw [← o.total, show D * x = 1 from mul_one_div_cancel (fusionGlobalFPDim_pos (C := C)).ne']
  have dy : (2 + 2 * q.otherW ^ 2 + q.otherZ ^ 2) * y = 1 :=
    mul_one_div_cancel q.otherD_pos.ne'
  have dt : (2 + 2 * (q.u : ℝ)^2 + (q.v : ℝ)^2) * t = 1 := by
    rw [← q.f_cast]
    exact mul_one_div_cancel (by exact_mod_cast q.f_pos.ne')
  let a := 2 * (x + y + t) - 1
  let b := 2 * (o.w * x + q.otherW * y + q.u * t)
  let c := o.z * x + q.otherZ * y + q.v * t
  have h : a = 0 ∧ b = 0 ∧ c = 0 := by
    apply q.linear_relation
    · unfold a b c
      linear_combination dx + y * q.pair_orth + t * q.orth
    · unfold a b c
      linear_combination dy + x * q.pair_orth + t * q.other_orth
    · unfold a b c
      linear_combination dt + x * q.orth + y * q.other_orth
  constructor
  · change x + y + t = 1 / 2
    unfold a at h
    linarith [h.1]
  · simpa only [x,y,t,b,c,mul_one_div,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] using h.2

end Orbit
end CatLib.RankFive.InvolutionOrbit
