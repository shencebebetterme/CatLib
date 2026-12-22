/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:18:43 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Mass

/-! # Three integral moments of the Perron row -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
open QuadraticCharacter
local notation "R" => Real.sqrt 2
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

include hs in
theorem eight_moments (dim : (∑ i, d i ^ 2) = (8:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ a b : L → ℤ, (∀ i, fusionFPDim ℂ i.rep = (a i:ℝ)+b i*(1+R)) ∧
      a (fusionUnitClass ℂ) = 1 ∧ b (fusionUnitClass ℂ) = 0 ∧
      (∑ i, a i ^ 2) = 2 ∧
      (((∑ i, b i ^ 2) = 2 ∧ (∑ i, a i*b i) = 0) ∨
       ((∑ i, b i ^ 2) = 6 ∧ (∑ i, a i*b i) = 2)) := by
  obtain ⟨τ,move,alt,coords⟩ := eight_mass P hs dim nw
  choose t b eq eq' using coords
  let a (i : L) := t i - b i
  let r (i : L) : ℝ := t i + b i*R
  let s (i : L) : ℝ := t i - b i*R
  have vx (i : L) : v i = (r i:ℂ) := congrArg Complex.ofReal (eq i)
  have vy (i : L) : τ (v i) = (s i:ℂ) := eq' i
  have u : v (fusionUnitClass ℂ) = 1 := by
    simp [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)]
  have un : r (fusionUnitClass ℂ) = 1 := by
    apply Complex.ofReal_injective
    rw [← vx,u,Complex.ofReal_one]
  have un' : s (fusionUnitClass ℂ) = 1 := by
    apply Complex.ofReal_injective
    rw [← vy,u,map_one,Complex.ofReal_one]
  unfold r at un
  unfold s at un'
  have bt : b (fusionUnitClass ℂ) = 0 := by
    have hz : (b (fusionUnitClass ℂ):ℝ)*R = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp hz).resolve_right (by positivity)
  have at' : a (fusionUnitClass ℂ) = 1 := by simpa [a,bt] using un
  refine ⟨a,b,fun i => by rw [eq]; simp only [a,Int.cast_sub]; ring,at',bt,?_⟩
  have ne : τ.toRingHom.comp f ≠ f := fun e => move
    ((fp_degree τ).symm.trans ((congrArg dualCodegree e).trans (fp_degree (RingEquiv.refl ℂ))))
  have orth : ∑ i, s i*r i = 0 := by
    have z := cross_character (τ.toRingHom.comp f) f
    rw [ite_eq_right ne] at z
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
    rw [Complex.ofReal_mul,← vy,← vx]
    simp
  have mass : (∑ i, r i^2) = D := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
    exact Finset.sum_congr rfl fun i _ => congrArg (·^2) (eq i).symm
  have conjmass : (↑(∑ i, s i^2 : ℝ) : ℂ) = τ F := by
    rw [← mass,Complex.ofReal_sum,Complex.ofReal_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_pow,Complex.ofReal_pow,map_pow,← vx,vy]
  let A := ∑ i, t i^2
  let B := ∑ i, b i^2
  let M := ∑ i, t i*b i
  have sqr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ab : (A:ℝ) - 2*B = 0 := by
    rw [← orth]
    simp only [A,B,Int.cast_sum,Int.cast_pow,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold r s
    linear_combination (b i:ℝ)^2 * sqr
  have plus : D = (A:ℝ) + 2*B + 2*M*R := by
    rw [← mass]
    simp only [A,B,M,Int.cast_sum,Int.cast_pow,Int.cast_mul,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold r
    linear_combination (b i:ℝ)^2 * sqr
  have minus : (∑ i, s i^2) = (A:ℝ) + 2*B - 2*M*R := by
    simp only [A,B,M,Int.cast_sum,Int.cast_pow,Int.cast_mul,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold s
    linear_combination (b i:ℝ)^2 * sqr
  have aa : ∑ i, a i^2 = A - 2*M + B := by
    simp [a,sub_sq,A,M,B,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  have bb : ∑ i, a i*b i = M - B := by
    simp [a,M,B,sq,sub_mul,Finset.sum_sub_distrib]
  rw [aa,bb]
  change _ ∧ (B = 2 ∧ _ ∨ B = 6 ∧ _)
  rcases alt with ⟨h,h'⟩|⟨h,h'⟩
  · have k := Complex.ofReal_injective (conjmass.trans h')
    have ha : A = 4 := by exact_mod_cast (show (A:ℝ) = 4 by linarith)
    have hb : B = 2 := by exact_mod_cast (show (B:ℝ) = 2 by linarith)
    have hm : M = 2 := by
      exact_mod_cast (show (M:ℝ) = 2 by apply mul_right_cancel₀ (show R ≠ 0 by positivity); linarith)
    omega
  · have k := Complex.ofReal_injective (conjmass.trans h')
    have ha : A = 12 := by exact_mod_cast (show (A:ℝ) = 12 by linarith)
    have hb : B = 6 := by exact_mod_cast (show (B:ℝ) = 6 by linarith)
    have hm : M = 8 := by
      exact_mod_cast (show (M:ℝ) = 8 by apply mul_right_cancel₀ (show R ≠ 0 by positivity); linarith)
    omega

end CatLib.SmallGlobal
