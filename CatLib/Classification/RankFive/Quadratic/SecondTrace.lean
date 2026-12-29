/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:18:57 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.SecondOrbit
import CatLib.Classification.RankFive.PerfectDimensions

/-! # Orthogonality and the length of the second orbit -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

namespace Frame

/-- A nonzero integral relation between the Perron dimensions whose
unit coefficient is zero or one needs at least two nonunit terms. -/
theorem long_relation (S : Frame C) (v : I → ℤ)
    (unit : 0 ≤ v o ∧ v o ≤ 1) (ne : 0 < ∑ i : I, v i ^ 2)
    (rel : ∑ i : I, (v i : ℂ) * d (of i.rep) = 0) :
    2 ≤ ∑ i : Nonunit C, v i.val ^ 2 := by
  by_contra! small
  have main : ∑ i : Nonunit C, (v i.val:ℝ) * fusionFPDim ℂ i.val.rep = -(v o:ℝ) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (o),row_unit,mul_one] at rel
    simp only [perron_entry] at rel
    have t := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans rel)
    exact_mod_cast t
  obtain ⟨i,h⟩ : ∃ i : Nonunit C, v i.val ≠ 0 := by
    by_contra! hz
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (o)] at ne
    simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero] at ne
    simp only [hz,Int.cast_zero,zero_mul,Finset.sum_const_zero,eq_neg_iff_add_eq_zero,
      zero_add,Int.cast_eq_zero] at main
    rw [main] at ne
    norm_num at ne
  have t : 1 ≤ v i.val ^2 := by have := sq_pos_of_ne_zero h; omega
  have b (j : Nonunit C) (hj : j ≠ i) : v j.val = 0 := by
    by_contra u
    have e := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset (Nonunit C)))
      (f:=fun k => v k.val ^2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hj.symm] at e
    have := sq_pos_of_ne_zero u
    omega
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [b j hj,Int.cast_zero,zero_mul])
    (by simp)] at main
  have gt := perfect_gt_two S.rank S.perfect (by rw [S.degree]; decide) i.val i.property
  have a : (0:ℝ) ≤ v o := by exact_mod_cast unit.1
  have l : (v o:ℝ) ≤ 1 := by exact_mod_cast unit.2
  rcases (show 1 ≤ v i.val ∨ v i.val ≤ -1 by omega) with pos|neg
  · have p : (1:ℝ) ≤ v i.val := by exact_mod_cast pos
    nlinarith only [gt,p,main,a]
  · have p : (v i.val:ℝ) ≤ -1 := by exact_mod_cast neg
    nlinarith only [gt,p,main,l]

namespace Second
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C} (B : Second S)

theorem zero_unit : B.coeff o = 0 := by
  have e : B.χ (of (o).rep) - B.ψ (of (o).rep) = (B.coeff o:ℂ)*(Real.sqrt S.c:ℂ) :=
    (B.coordinates o).difference
  rw [row_unit,row_unit,sub_self] at e
  exact_mod_cast (mul_eq_zero.mp e.symm).resolve_right (radical_ne _)

theorem relations : (∑ i : I, B.χ (of i.rep) * d (of i.rep)) = 0 ∧
    (∑ i : I, B.ψ (of i.rep) * d (of i.rep)) = 0 := by
  exact ⟨perron_orthogonal (B.triple.mem.mpr (Or.inl rfl)),
    perron_orthogonal (B.triple.mem.mpr (Or.inr (Or.inl rfl)))⟩

theorem coeff_relation : ∑ i : I, (B.coeff i:ℂ) * d (of i.rep) = 0 := by
  apply mul_right_cancel₀ (radical_ne S)
  rw [Finset.sum_mul,zero_mul,← sub_self (0:ℂ)]
  conv_rhs => lhs; rw [← B.relations.1]
  conv_rhs => rhs; rw [← B.relations.2]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,(B.coordinates i).difference]
  unfold coeff
  ring

theorem trace_lower : 2*S.c ≤ B.H.trace := by
  have tr := B.trace_eq
  have ht : 0 < B.H.trace := by
    have e := B.H.sum
    exact Nat.cast_pos (α:=ℝ) |>.mp (e.symm ▸ add_pos B.H.hi_pos B.H.lower_pos)
  have pos : 0 < ∑ i : I, B.coeff i ^2 := by
    by_contra! h
    have q := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (B.coeff i))
    rw [le_antisymm h q,mul_zero] at tr
    omega
  have h := S.long_relation _ (by rw [B.zero_unit]; decide) pos B.coeff_relation
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (o),B.zero_unit,zero_pow (by decide : 2 ≠ 0),
    zero_add] at tr
  have t : (2:ℤ)*S.c ≤ B.H.trace := by
    rw [tr,mul_comm]
    exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)
  exact_mod_cast t

end Second
end Frame

namespace Frame.Second
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C} (B : Second S)

private theorem trace_product :
    ∑ i : I, (B.χ (of i.rep) + B.ψ (of i.rep)) * (B.coeff i:ℂ) = B.H.coeff := by
  have x := cross_character B.χ B.χ
  have y := cross_character B.ψ B.ψ
  simp only [B.real,ite_true,B.hi] at x
  simp only [B.other_real,ite_true,B.lo] at y
  have diff : (B.H.hi:ℂ) - B.H.lo = B.H.coeff * (Real.sqrt S.c:ℂ) := by
    exact_mod_cast B.H.difference
  apply mul_right_cancel₀ S.radical_ne
  rw [Finset.sum_mul,← diff,← x,← y,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,coeff,← (B.coordinates i).difference]
  ring

private theorem trace_square :
    ∑ i : I, (B.χ (of i.rep) + B.ψ (of i.rep)) ^ 2 = (B.H.trace:ℂ) := by
  have x := cross_character B.χ B.χ
  have y := cross_character B.ψ B.ψ
  have z := cross_character B.χ B.ψ
  simp only [B.real,ite_true,B.hi] at x
  simp only [B.other_real,ite_true,B.lo] at y
  simp only [B.other_real,ite_eq_right B.triple.left] at z
  have tr : (B.H.trace:ℂ) = (B.H.hi:ℂ) + B.H.lo := by exact_mod_cast B.H.sum
  simp only [add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    tr,z,mul_zero,add_zero]
  rw [← x,← y]
  simp only [pow_two]

/-- At trace ten and discriminant five, the coefficients of the
constant term in the integral basis (1,(1+√5)/2) form a relation
of length two containing the tensor unit, which is impossible. -/
theorem no_trace_ten (disc : S.c = 5) (tr : B.H.trace = 10)
    (coeff : B.H.coeff = 2) : False := by
  let v (i : I) := ((B.coordinates i).trace - B.coeff i) / 2
  have spec (i : I) : 2 * (v i : ℂ) =
      B.χ (of i.rep) + B.ψ (of i.rep) - B.coeff i := by
    rw [← (B.coordinates i).sum]
    have p := (B.coordinates i).parity
    rw [show (S.c:ℤ) = 5 by exact_mod_cast disc] at p
    dsimp only [v,Second.coeff]
    exact_mod_cast (show 2 * (((B.coordinates i).trace - (B.coordinates i).coeff) / 2) =
        (B.coordinates i).trace - (B.coordinates i).coeff by omega)
  have unit : v o = 1 := by
    have e := spec o
    rw [row_unit,row_unit,B.zero_unit,Int.cast_zero] at e
    exact_mod_cast (show (v o:ℂ) = 1 by linear_combination e / 2)
  have rel : ∑ i : I, (v i:ℂ) * d (of i.rep) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    simp only [Finset.mul_sum,← mul_assoc,spec,sub_mul,add_mul,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,B.relations.1,B.relations.2,B.coeff_relation,zero_add,
      sub_zero,mul_zero]
  have mass : ∑ i : I, B.coeff i ^ 2 = 2 := by
    have t := B.trace_eq
    rw [tr] at t
    have e : (S.c:ℤ) = 5 := by exact_mod_cast disc
    rw [e] at t
    omega

  have len : ∑ i : I, v i ^ 2 = 2 := by
    have b : ∑ i : I, (B.coeff i : ℂ) ^ 2 = 2 := by exact_mod_cast mass
    have t : (2:ℂ)^2 * (∑ i : I, (v i:ℂ)^2) = 8 := by
      rw [Finset.mul_sum]
      simp only [← mul_pow,spec,sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.mul_sum,B.trace_square,B.trace_product,b,tr,coeff]
      norm_num
    exact_mod_cast (show ∑ i : I, (v i:ℂ)^2 = 2 by linear_combination t / 4)
  have l := S.long_relation v (by rw [unit]; decide) (by rw [len]; decide) rel
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (o),unit,one_pow] at len
  change 1 + ∑ i : Nonunit C, v i.val ^ 2 = 2 at len
  linarith only [len,l]

end Frame.Second

namespace Frame.Second
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C} (B : Second S)

/-- All complementary irrational codegrees have now reduced to a
single norm, to which the odd-norm indicator formula applies. -/
theorem survivor (proj : S.P.gap^2 + B.H.gap^2 ≤ 1 / (S.c:ℝ))
    (inert : B.f = 3 → 12 ≤ S.c) :
    S.c = 5 ∧ B.H.norm = 45 ∧ B.H.mass = 1 / 3 ∧ B.f = 4 ∧
      S.P.mass = 5/12 ∧ 720 ∣ S.P.norm := by
  obtain ⟨disc,lo⟩ := two_pairs_discr S.P B.H S.trace_lower B.trace_lower proj
    S.discr B.lower inert B.mass
  have v := two_pairs disc S.unit_eq S.trace_lower S.trace_div B.unit_eq
    B.trace_lower B.trace_div (S.P.gap_pos S.ord) (B.H.gap_pos B.order)
    lo B.mass proj (S.rational_norm_dvd _ B.third) B.norm_dvd
  exact ⟨disc, v.resolve_left fun h => B.no_trace_ten disc h.1 h.2⟩

end Frame.Second

end CatLib.RankFive.Quadratic
