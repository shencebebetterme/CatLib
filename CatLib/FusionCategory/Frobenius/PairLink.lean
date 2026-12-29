/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:31:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairFirst
public import CatLib.FusionCategory.Center.CharacterLabel

/-! # Normalized character values on central restrictions

Interchanging the Hopf link arguments turns a character value on
the underlying object into an algebraic integer after normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
open IntrinsicSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C
open CharacterProjector
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)

theorem normalized_character [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (χ : GrothendieckRing C →+* ℂ) (j : J) :
    IsIntegral ℤ (((∑ i : I, pivotalDimension ℂ p i.rep ^ 2) / dualCodegree χ) *
      χ (GrothendieckRing.of j.rep.1) / pivotalDimension ℂ p j.rep.1) := by
  let := FusionCategory.ofExisting ℂ (Center C)
  let r := ribbonCenterOfSpherical ℂ p hs
  obtain ⟨-,-,row⟩ := characterLabel_spec p hs χ
  let a := characterLabel p hs χ
  have link := grothendieck_character_isIntegral (hopfLinkCharacter r j)
    (GrothendieckRing.of a.rep)
  rw [hopfLinkCharacter_simple,sMatrix_swap,
    centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)] at link
  have nz := sphericalGlobalDimension_ne_zero p hs
  have eq := (div_eq_iff nz).mp (show r.sMatrix ℂ a j / _ = _ from row j)
  rw [show r.sMatrix ℂ a j = _ from eq] at link
  convert link using 1
  ring

theorem pair_link_witness {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) {n : ℕ}
    (en : f y ^ 2 / pairEigenvalue x y = n) :
    ∃ r l : ℕ, 0 < (r : ℝ) - f x / f y * l ∧
      IsIntegral ℤ (((n : ℝ) * (((r : ℝ) - f x / f y * l) / (f x / f y * r + l))^2 : ℝ) : ℂ) := by
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs,hp⟩ := positive_spherical_of_pseudoUnitary (pseudoUnitary_of_weaklyIntegral weak)
  obtain ⟨χ,hx,hy,code⟩ := pair_character two odd ne pair sd
  let a := Real.sqrt (pairEigenvalue x y)
  have pe := eigenvalue_pos two odd ne pair sd
  have pa : 0 < a := Real.sqrt_pos.mpr pe
  have px := pos x
  have py := pos y
  have ea : a^2 = pairEigenvalue x y := Real.sq_sqrt pe.le
  obtain ⟨j,lo,_⟩ := positive_deviation two odd ne pair sd p hs pa
    (mul_pos (div_pos px py) pa) ea.symm rfl
  let r := B x j
  let l := B y j
  change 0 < a*r - f x / f y * a * l at lo
  have nz : r ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,mul_zero,zero_sub] at lo
    exact (not_lt_of_ge (by positivity)) (neg_pos.mp lo)
  have pr := Nat.pos_of_ne_zero nz
  have supp := (odd_row_support two odd pair p hs j (.inl nz)).1
  have chi : χ (GrothendieckRing.of j.rep.1) = ((a * (r - f x / f y * l) : ℝ) : ℂ) := by
    rw [GrothendieckRing.of_eq_sum_simples ℂ,map_sum]
    have eq := odd_row_sum ne j supp (fun i => χ (GrothendieckRing.of i.rep))
    refine Eq.trans (b := ∑ i : I, (B i j : ℂ) * χ (GrothendieckRing.of i.rep)) ?_ ?_
    · refine sum_congr rfl fun i _ => ?_
      simp [zsmul_eq_mul]
      exact .inl rfl
    rw [eq,hx,hy]
    simp only [a,r,l,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_natCast]
    ring
  obtain ⟨denom,num⟩ := pair_dimensions two ne pair p hp j supp
  change pivotalDimension ℂ p j.rep.1 = ((r * f x + l * f y : ℝ) : ℂ) at denom
  have h := (normalized_character p hs χ j).pow 2
  rw [denom,num,code,chi,← Complex.ofReal_div,← Complex.ofReal_mul,
    ← Complex.ofReal_div,← Complex.ofReal_pow] at h
  refine ⟨r,l,?_,?_⟩
  · apply pos_of_mul_pos_left _ pa.le
    linarith
  convert h using 2
  rw [← en,← ea]
  field_simp
  ring

end Perron
end CatLib.Frobenius.Tower
