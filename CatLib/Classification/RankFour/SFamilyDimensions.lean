/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:54:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairFamilies

/-! # Positive spherical embeddings for the rank-four S(m) family -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter PairForm DualPairCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace SFamily

/-- The positive root gives the common dimension of the dual pair. The
nontrivial action on that root separates its rational coefficients. -/
structure Embedding (x : Fin 4 ≃ SimpleClass C) (p : PivotalStructure C) (m : ℕ) where
  d : ℝ
  pos : 0<d
  square : d^2=1+2*(m:ℝ)*d
  σ : ℂ ≃ₐ[ℚ] ℂ
  τ : ℂ ≃ₐ[ℚ] ℂ
  moved : τ (d:ℂ)≠(d:ℂ)
  values : ∀ i, σ (pivotalDimension ℂ p (x i).rep)= ![1,1,(d:ℂ),(d:ℂ)] i

theorem exists_embedding (x : Fin 4 ≃ SimpleClass C) (unit : x 0=fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i)=x (pairDual i))
    (p : PivotalStructure C) (hs : p.IsSpherical) {m : ℕ} (positive : 0<m)
    (table : categoryTable ℂ x=dualPairTable 0 0 0 1 m m) : Nonempty (Embedding x p m) := by
  let P : PairForm := ⟨0,0,0,1,m,m,by simp [DualPairEquations]⟩
  have tab (i j k) : (categoryTable ℂ x i j k:ℤ)=P.table i j k := by
    rw [table]; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  obtain ⟨s,sval⟩ := pivotal_real_coordinates x unit dual P tab p hs
  have xx := s.mult 2 2
  have xz := s.mult 2 3
  norm_num [P,PairForm.table,dualPairTable,Fin.sum_univ_four,Matrix.cons_val] at xx xz
  have v : s.v=1 := by linarith only [xx,xz]
  have w : s.w^2=1+2*(m:ℝ)*s.w := by nlinarith only [xz]
  have dim : pivotalDimension ℂ p (x 2).rep=(s.w:ℂ) := sval 2
  have alg : IsIntegral ℤ (s.w:ℂ) := dim ▸ pivotalDimension_isIntegral ℂ p (x 2).rep
  have negFix : ¬∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (s.w:ℂ)=(s.w:ℂ) := by
    intro fix
    obtain ⟨a,ha⟩ := integer_of_fixed_complex alg fix
    have ar : (a:ℝ)=s.w := by exact_mod_cast ha
    rw [←ar] at w
    have eq : a*(a-2*(m:ℤ))=1 := by exact_mod_cast (by nlinarith only [w] : (a:ℝ)*(a-2*(m:ℝ))=1)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one eq with ha|ha <;> rw [ha] at eq <;> omega
  push Not at negFix
  obtain ⟨τ,moves⟩ := negFix
  have wc : (s.w:ℂ)^2=1+2*(m:ℂ)*(s.w:ℂ) := by exact_mod_cast w
  have tw : τ (s.w:ℂ)^2=1+2*(m:ℂ)*τ (s.w:ℂ) := by
    simpa [map_ofNat] using congrArg τ wc
  have alt : τ (s.w:ℂ)=2*(m:ℂ)-(s.w:ℂ) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (τ (s.w:ℂ)-(s.w:ℂ))*(τ (s.w:ℂ)-(2*(m:ℂ)-(s.w:ℂ)))=0 by
      linear_combination tw-wc)).resolve_left (sub_ne_zero.mpr moves)
  by_cases pos : 0<s.w
  · refine ⟨⟨s.w,pos,w,AlgEquiv.refl,τ,moves,?_⟩⟩
    intro i
    change pivotalDimension ℂ p (x i).rep=_
    simpa only [v,Complex.ofReal_one] using sval i
  · let d := 2*(m:ℝ)-s.w
    have pd : 0<d := by
      dsimp [d]
      have mp : (0:ℝ)<m := by exact_mod_cast positive
      linarith
    have val : (d:ℂ)=τ (s.w:ℂ) := by simpa [d] using alt.symm
    refine ⟨⟨d,pd,by dsimp [d]; linear_combination w,τ,τ,?_,?_⟩⟩
    · intro eq
      rw [val] at eq
      exact moves (τ.injective eq)
    · intro i
      rw [sval,v]
      fin_cases i <;> simp [Matrix.cons_val,val]

namespace Embedding
variable {x : Fin 4 ≃ SimpleClass C} {p : PivotalStructure C} {m : ℕ} (E : Embedding x p m)

omit [Fintype (SimpleClass C)] in
/-- The coefficients of 1 and d in an integral linear combination are unique. -/
theorem compare {a b c e : ℤ} (h : (a:ℝ)+b*E.d=c+e*E.d) : a=c ∧ b=e := by
  have z : (a:ℂ)+b*(E.d:ℂ)=c+e*(E.d:ℂ) := by exact_mod_cast h
  have tz : (a:ℂ)+b*E.τ (E.d:ℂ)=c+e*E.τ (E.d:ℂ) := by simpa using congrArg E.τ z
  have eq : (b:ℂ)=e := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((b:ℂ)-e)*(E.τ (E.d:ℂ)-(E.d:ℂ))=0 by
      linear_combination tz-z)).resolve_right (sub_ne_zero.mpr E.moved)
  have be : b=e := by exact_mod_cast eq
  subst e
  exact ⟨by exact_mod_cast (add_right_cancel h),rfl⟩

theorem global : E.σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)=(2+2*E.d^2:ℝ) := by
  rw [←x.sum_comp,Fin.sum_univ_four]
  simp [E.values,Matrix.cons_val]
  ring

end Embedding
end SFamily
end CatLib.RankFour
