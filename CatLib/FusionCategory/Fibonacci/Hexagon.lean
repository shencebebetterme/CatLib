/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:15:10 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Equations
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # The Fibonacci hexagon in a trivalent basis -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Split.MatrixData
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits BraidedCategory
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {A : C} {S : Split A} (D : MatrixData S)

private theorem slide_left :
    S.l ≫ (β_ (A ⊗ A) A).hom ≫ (α_ _ _ _).inv = S.r := by
  rw [l,assoc,braiding_naturality_left_assoc,braiding_tensorUnit_left,assoc,
    Iso.inv_hom_id_assoc,r]

private theorem slide_right {z : ℂ} (cross : S.tr ≫ (β_ A A).hom = z • S.tr) :
    S.ll ≫ (β_ (A ⊗ A) A).hom ≫ (α_ _ _ _).inv = z • S.rr := by
  rw [ll,assoc,braiding_naturality_left_assoc,← assoc,cross,Linear.smul_comp,rr]

variable {x z : ℂ} (vac : S.cup ≫ (β_ A A).hom = x • S.cup) (cross : S.tr ≫ (β_ A A).hom = z • S.tr)

include D vac cross in
private theorem resolve_crossing :
    D.c • S.r + D.d • (z • S.rr) =
      z • (D.c • (x • S.l) + D.d • (z • S.ll)) := by
  have e := (S.tr ≫ A ◁ S.tr) ≫= hexagon_reverse A A A
  have lhs : S.l ≫ (β_ A A).hom ▷ A = x • S.l := by
    rw [l,assoc,← comp_whiskerRight,vac,MonoidalLinear.smul_whiskerRight,Linear.comp_smul]
  have rhs : S.ll ≫ (β_ A A).hom ▷ A = z • S.ll := by
    rw [ll,assoc,← comp_whiskerRight,cross,MonoidalLinear.smul_whiskerRight,Linear.comp_smul]
  have p : (S.tr ≫ A ◁ S.tr) ≫ A ◁ (β_ A A).hom = z • (S.tr ≫ A ◁ S.tr) := by
    rw [assoc,← whiskerLeft_comp,cross,MonoidalLinear.whiskerLeft_smul,Linear.comp_smul]
  have t : (S.tr ≫ A ◁ S.tr) ≫ (α_ _ _ _).inv = D.c • S.l + D.d • S.ll := by
    rw [assoc]; exact D.stay
  rw [← assoc,t,Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,slide_left,
    slide_right cross,← assoc,p,Linear.smul_comp,← assoc,t,Preadditive.add_comp,
    Linear.smul_comp,Linear.smul_comp,lhs,rhs] at e
  exact e

include D vac cross in
theorem hexagon [Simple A] : z ^ 2 + D.a * z + 1 = 0 ∧ x = z ^ 2 := by
  have e := D.resolve_crossing vac cross
  let p := S.mul ▷ A ≫ S.mul
  have lp : S.l ≫ p = 0 := by simp [l,p,← comp_whiskerRight_assoc,S.cup_mul]
  have llp : S.ll ≫ p = 𝟙 A := by simp [ll,p,← comp_whiskerRight_assoc,S.tr_mul]
  rw [D.move,D.stay] at e
  have r := e =≫ S.proj
  have s := e =≫ p
  simp only [Preadditive.add_comp,Linear.smul_comp,S.l_proj,S.ll_proj,lp,llp,smul_zero,
    add_zero,zero_add,← add_smul,smul_smul] at r s
  have r' := smul_left_injective ℂ (id_nonzero A) r
  have s' := smul_left_injective ℂ (id_nonzero A) s
  obtain ⟨_,hd,hbc,ha,hc⟩ := D.solve
  have na : D.a ≠ 0 := by intro h; simp [h] at ha
  have quad : z ^ 2 + D.a * z + 1 = 0 := by
    apply mul_left_cancel₀ na
    rw [mul_zero]
    rw [hd] at s'
    linear_combination s' - hbc
  refine ⟨quad,?_⟩
  have nz : z ≠ 0 := by intro h; simp [h] at quad
  rw [hd] at r'
  apply mul_left_cancel₀ (mul_ne_zero hc nz)
  linear_combination -r' - D.c * (z - D.a) * quad - D.c * z * ha

include D in
theorem eigenvalues [Simple A] (dim : fusionFPDim ℂ A = φ) :
    ∃ z : ℂ, z ^ 2 + D.a * z + 1 = 0 ∧
      S.tr ≫ (β_ A A).hom = z • S.tr ∧ S.cup ≫ (β_ A A).hom = z ^ 2 • S.cup := by
  obtain ⟨x,v⟩ := S.cup_span dim (S.cup ≫ (β_ A A).hom)
  obtain ⟨z,w⟩ := S.tr_span dim (S.tr ≫ (β_ A A).hom)
  obtain ⟨q,rfl⟩ := D.hexagon v w
  exact ⟨z,q,w,v⟩

omit [BraidedCategory C] in
/-- The negative of the trivalent eigenvalue is a primitive fifth root. -/
theorem primitive [Simple A] {z : ℂ} (q : z ^ 2 + D.a * z + 1 = 0) :
    IsPrimitiveRoot (-z) 5 := by
  have cycl : z^4 - z^3 + z^2 - z + 1 = 0 := by
    linear_combination (z^2 - (1 + D.a)*z + 1)*q + z^2*D.solve.2.2.2.1
  have pow : (-z)^5 = 1 := by linear_combination -(z+1)*cycl
  have ord : orderOf (-z) = 5 := by
    refine ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left ?_
    intro e
    have h : z = -1 := neg_eq_iff_eq_neg.mp (orderOf_eq_one_iff.mp e)
    rw [h] at cycl
    norm_num at cycl
  exact ord ▸ IsPrimitiveRoot.orderOf (-z)

end CatLib.Fibonacci.Split.MatrixData
