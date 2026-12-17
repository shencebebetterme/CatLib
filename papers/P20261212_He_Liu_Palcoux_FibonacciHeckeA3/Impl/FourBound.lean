/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Mixed
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Overlap
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Symmetry

/-! # A short alternative proof of the rank bound in Proposition 8.2

A functor from a two-simple module of squared scale `4 + 6φ` has
column Gram matrix with entries `4,6,10`. In particular, its two columns
and their difference cannot cover eight simple objects. Adjointness
and positivity show that every simple has to occur. This replaces the
classification of the parabolic dual in the dimension argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open DualModuleCategory Frobenius.Local RightExactModuleFunctor Actions
open scoped goldenRatio Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u

namespace MixedFour

theorem card_le_six {I : Type*} [Fintype I] (a b : I → ℕ) (x : I → ℝ)
    (m w : ℝ) (pm : 0 < m) (pw : 0 < w) (px : ∀ i, 0 < x i)
    (sq : w ^ 2 = 4 + 6 * φ)
    (left : ∑ i, (a i : ℝ) * x i = w * m)
    (right : ∑ i, (b i : ℝ) * x i = w * (φ * m))
    (adj : ∀ i, w * x i = a i * m + b i * (φ * m)) :
    Fintype.card I ≤ 6 := by
  have gram (c : I → ℕ) : (∑ i, (c i : ℝ) * x i) * w =
      (((∑ i, c i * a i : ℕ) : ℝ) + ((∑ i, c i * b i : ℕ) : ℝ) * φ) * m := by
    push_cast
    rw [Finset.sum_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (c i : ℝ) * adj i
  have p : (((∑ i, a i * a i : ℕ) : ℝ) + ((∑ i, a i * b i : ℕ) : ℝ) * φ) =
      ((4 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) * φ := by
    apply mul_right_cancel₀ pm.ne'
    rw [← gram, left]
    push_cast
    linear_combination m * sq
  have q : (((∑ i, b i * a i : ℕ) : ℝ) + ((∑ i, b i * b i : ℕ) : ℝ) * φ) =
      ((6 : ℕ) : ℝ) + ((10 : ℕ) : ℝ) * φ := by
    apply mul_right_cancel₀ pm.ne'
    rw [← gram, right]
    push_cast
    linear_combination (φ*m) * sq + 6*m * Real.goldenRatio_sq
  obtain ⟨x1,x2⟩ := GoldenRatio.coeff_nat p
  obtain ⟨_,x3⟩ := GoldenRatio.coeff_nat q
  have le (i : I) : 1 + 2 * (a i * b i) ≤ 2 * (a i * a i) + b i * b i := by
    by_cases h : a i = 0
    · have hb : b i ≠ 0 := by
        intro hz
        have g := adj i
        simp only [h,hz,Nat.cast_zero,zero_mul,add_zero] at g
        exact (mul_pos pw (px i)).ne' g
      have pos : 1 ≤ b i := Nat.one_le_iff_ne_zero.mpr hb
      rw [h]
      nlinarith
    · have pos : 1 ≤ a i := Nat.one_le_iff_ne_zero.mpr h
      have t : (2 : ℤ) * (a i * (b i : ℤ)) + 1 ≤
          2 * ((a i : ℤ) * a i) + (b i : ℤ)*b i := by
        have ha : (1 : ℤ) ≤ a i := by exact_mod_cast pos
        nlinarith [sq_nonneg ((a i : ℤ) - b i)]
      rw [add_comm]
      exact_mod_cast t
  have bd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    x1,x2,x3, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at bd
  omega

end MixedFour

namespace HeckeRules
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) {M N : SemisimpleModuleModel.{u} ℂ C}
local notation "K" => RightExactModuleFunctor C M.carrier N.carrier ℂ

/-- A simple of squared weight `4 + 6φ` in the mixed category rules
out transport to a module of rank eight. -/
theorem target_rank_le_six (hm : H.Lifts M .r2)
    (F : RightExactModuleFunctor C M.carrier N.carrier ℂ) (w : ℝ)
    (scale : ∀ m, mixedWeight N (F.obj.toFunctor.obj m) = w * mixedWeight M m)
    (sq : w^2 = 4 + 6*φ) : Nat.card (SimpleClass N.carrier) ≤ 6 := by
  let := finite_model M
  let := finite_model N
  let := M.nonzero
  let := N.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  obtain ⟨f,hf⟩ := hm
  obtain ⟨hd,nm⟩ := mixedWeight_spec M
  obtain ⟨ht,nn⟩ := mixedWeight_spec N
  let m := (f (0 : Fin 2)).rep
  let n := (f (1 : Fin 2)).rep
  have ratio : mixedWeight M n = φ * mixedWeight M m := (H.weights_two M f hf).1
  let G := rightAdjointData F (HeckeCenter.exactAction N)
  obtain ⟨c,pc,ca,cb⟩ := mixed_adjoint_scale hd ht M.semisimple N.semisimple
    M.indecomposable N.indecomposable nm nn F G.1 G.2.adj
  have pm : 0 < mixedWeight M m := hd.simple_pos _
  have same : c = w := mul_right_cancel₀ pm.ne' ((ca m).symm.trans (scale m))
  subst c
  have pw : 0 < w := by nlinarith [Real.goldenRatio_pos]
  let t (i : SimpleClass N.carrier) := mixedWeight N i.rep
  let u (z : M.carrier) (i : SimpleClass N.carrier) :=
    Module.finrank ℂ (F.obj.toFunctor.obj z ⟶ i.rep)
  have eval (z : M.carrier) : ∑ i, (u z i : ℝ) * t i = w * mixedWeight M z :=
    (dim_sum ht N.semisimple _).trans (scale z)
  rw [Nat.card_eq_fintype_card]
  apply MixedFour.card_le_six (u m) (u n) t _ w pm pw ht.simple_pos sq (eval m)
    ((eval n).trans (congrArg (w * ·) ratio))
  intro i
  let : F.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : F.obj.toFunctor.Linear ℂ := F.property.2
  let : G.1.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.1.property.1
  let : G.1.obj.toFunctor.Linear ℂ := G.1.property.2
  have a := dim_sum hd M.semisimple (G.1.obj.toFunctor.obj i.rep)
  rw [← f.sum_comp, cb] at a
  have comp (j : SimpleClass M.carrier) :
      Module.finrank ℂ (G.1.obj.toFunctor.obj i.rep ⟶ j.rep) = u j.rep i :=
    ((M.semisimple _).finrank_simple_swap ℂ j).symm.trans
      (LinearAdjunction.homEquiv ℂ G.2.adj j.rep i.rep).finrank_eq
  change (∑ j : Fin 2, (Module.finrank ℂ (G.1.obj.toFunctor.obj i.rep ⟶ (f j).rep) : ℝ) *
    mixedWeight M (f j).rep) = _ at a
  rw [Fin.sum_univ_two, comp, comp] at a
  rw [← ratio]
  exact a.symm

end HeckeRules
end CatLib.MoritaClassification
