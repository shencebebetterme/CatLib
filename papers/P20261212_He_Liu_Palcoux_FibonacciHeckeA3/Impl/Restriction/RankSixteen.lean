/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Invertibles

/-! # The two rank-sixteen actions

Four integral combinations of evaluation rows express the dimensions of
all simples. Their total squared norm is twelve, exactly the rank of the
dual. By positivity every column is therefore a positive coordinate vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter.RankSixteen
open CategoryTheory MonoidalCategory Actions Matrix
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def G : Matrix (Fin 16) (Fin 16) ℤ := !![
  2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
  1,2,2,0,1,0,0,0,0,0,0,0,0,0,0,0;
  1,2,2,0,1,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0;
  0,1,1,0,2,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0;
  0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,1;
  0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0;
  0,0,0,0,0,0,0,1,0,2,0,1,0,1,0,0;
  0,0,0,0,0,0,0,0,0,0,2,0,1,0,1,1;
  0,0,0,0,0,1,0,0,0,1,0,2,0,1,0,0;
  0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0;
  0,0,0,1,0,1,0,1,0,1,0,1,0,3,0,0;
  0,0,0,0,0,0,1,0,1,0,1,0,1,0,3,1;
  0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,2]

theorem gram_eq : Model.r16.leftGram = G := by
  ext i j
  revert i j
  decide +kernel

theorem gram_eq' : Model.r16'.leftGram = G := by
  ext i j
  revert i j
  decide +kernel

private theorem one (x : ℤ) (h : x * x = 1) (y : ℝ) (hy : 0 < y)
    (p : 0 < (x : ℝ) * y) : x = 1 := by
  have e := pos_of_mul_pos_left p hy.le
  have : 0 < x := by exact_mod_cast e
  nlinarith

private theorem shape (a b c d : ℤ) (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 0 < a + b * p + c * q + d * r)
    (s : a*a + b*b + c*c + d*d = 1) (f : ℝ → ℕ) :
    (f (a + b * p + c * q + d * r) : ℤ) =
      (a*a) * f 1 + (b*b) * f p + (c*c) * f q + (d*d) * f r := by
  have ha := mul_self_nonneg a
  have hb := mul_self_nonneg b
  have hc := mul_self_nonneg c
  have hd := mul_self_nonneg d
  by_cases x : a*a = 1
  · have zb : b = 0 := mul_self_eq_zero.mp (by omega)
    have zc : c = 0 := mul_self_eq_zero.mp (by omega)
    have zd : d = 0 := mul_self_eq_zero.mp (by omega)
    have := one a x 1 zero_lt_one (by simpa [zb,zc,zd] using h)
    simp [this,zb,zc,zd]
  have za : a = 0 := mul_self_eq_zero.mp (by omega)
  by_cases y : b*b = 1
  · have zc : c = 0 := mul_self_eq_zero.mp (by omega)
    have zd : d = 0 := mul_self_eq_zero.mp (by omega)
    have := one b y p hp (by simpa [za,zc,zd] using h)
    simp [za,this,zc,zd]
  have zb : b = 0 := mul_self_eq_zero.mp (by omega)
  by_cases z : c*c = 1
  · have zd : d = 0 := mul_self_eq_zero.mp (by omega)
    have := one c z q hq (by simpa [za,zb,zd] using h)
    simp [za,zb,this,zd]
  have zc : c = 0 := mul_self_eq_zero.mp (by omega)
  have := one d (by omega) r hr (by simpa [za,zb,zc] using h)
  simp [za,zb,zc,this]

theorem realizes {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (n : Fintype.card (SimpleClass C) = 12)
    (F : Matrix (Fin 16) (SimpleClass C) ℤ) (gram : F * Fᵀ = G)
    (dims : ∀ j, fusionFPDim ℂ j.rep = ∑ i, (F i j : ℝ) * φ ^ rank16.height i) :
    ∃ e, Row.r16.Realizes (C := C) e := by
  have g (i j) : F i ⬝ᵥ F j = G i j := congrArg (fun B => B i j) gram
  have h₂ : F 2 = F 1 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,g]
    decide +kernel
  have h11 : F 11 = F 5 + F 9 - F 7 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have h13 : F 13 = F 3 + F 5 + F 7 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have h14 : F 14 = F 6 + F 8 + F 12 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have h15 : F 15 = F 6 + F 10 - F 12 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  let a := F 0 + F 4 - F 1
  let b := F 1
  let c := F 3 + F 8 + F 9 - F 7 + F 10 - F 12
  let d := F 5 + F 6 + F 7 + F 12
  have aa : a ⬝ᵥ a = 2 := by
    simp only [a,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have bb : b ⬝ᵥ b = 2 := g 1 1
  have cc : c ⬝ᵥ c = 4 := by
    simp only [c,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have dd : d ⬝ᵥ d = 4 := by
    simp only [d,add_dotProduct,dotProduct_add,g]
    decide +kernel
  let p := 1 + 2*φ
  let q := 2 + 4*φ
  let r := 4 + 6*φ
  have dim (j) : fusionFPDim ℂ j.rep = a j + b j * p + c j * q + d j * r := by
    have z : φ^3 = 2*φ + 1 := by rw [pow_succ, Real.goldenRatio_sq]; nlinarith [Real.goldenRatio_sq]
    have w : φ^4 = 3*φ + 2 := by rw [pow_succ,z]; nlinarith [Real.goldenRatio_sq]
    rw [dims]
    simp [rank16,Fin.sum_univ_succ,h₂,h11,h13,h14,h15,w,z,Real.goldenRatio_sq,a,b,c,d,p,q,r]
    ring
  have pos (j) : 0 < a j + b j * p + c j * q + d j * r := dim j ▸ fusionFPDim_rep_pos ℂ j
  let E (j) := a j*a j + b j*b j + c j*c j + d j*d j - 1
  have en (j) : 0 ≤ E j := by
    have t : a j ≠ 0 ∨ b j ≠ 0 ∨ c j ≠ 0 ∨ d j ≠ 0 := by
      by_contra! e
      have := pos j
      simp [e] at this
    have lo (x : ℤ) (nx : x ≠ 0) : 1 ≤ x*x := by
      have := mul_self_nonneg x
      have := mt mul_self_eq_zero.mp nx
      omega
    unfold E
    have := mul_self_nonneg (a j)
    have := mul_self_nonneg (b j)
    have := mul_self_nonneg (c j)
    have := mul_self_nonneg (d j)
    rcases t with t|t|t|t <;> have := lo _ t <;> omega
  unfold dotProduct at aa bb cc dd
  have zero : ∑ j, E j = 0 := by
    simp only [E, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ,n,aa,bb,cc,dd]
    decide
  have eq (j) := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => en i)).mp
    zero j (Finset.mem_univ _))
  refine identify Row.r16.dim (fun j : SimpleClass C => fusionFPDim ℂ j.rep) ?_
  intro f
  have term (j) := shape _ _ _ _ p q r (by unfold p; linarith [Real.goldenRatio_pos])
    (by unfold q; linarith [Real.goldenRatio_pos]) (by unfold r; linarith [Real.goldenRatio_pos])
    (pos j) (eq j) f
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum,Nat.cast_sum]
  simp only [dim,term,Finset.sum_add_distrib,← Finset.sum_mul,aa,bb,cc,dd]
  change (∑ i : Fin 12, (f (Row.r16.dim i) : ℤ)) = _
  norm_num [Fin.sum_univ_succ,Row.dim,Row.a,Row.b,p,q,r]
  ring

end CatLib.MoritaClassification.HeckeCenter.RankSixteen
