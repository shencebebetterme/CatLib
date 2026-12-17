/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Invertibles

/-! # Dimension list of the commutative dual of rank seven

The evaluation Gram has rank five. Five binary rows distinguish its
potential column types, and three saturated inner products rule out
the extraneous types. A weighted sum of pairings counts the columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory Actions Matrix
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 405000
set_option maxRecDepth 4096

namespace RankTen
variable {J : Type*} [Fintype J]

private def G : Matrix (Fin 10) (Fin 10) ℤ := !![
  3,1,1,1,0,1,0,0,2,0;
  1,2,0,2,1,1,1,1,3,0;
  1,0,3,0,1,2,1,1,2,2;
  1,2,0,2,1,1,1,1,3,0;
  0,1,1,1,3,2,3,3,3,2;
  1,1,2,1,2,3,2,2,4,1;
  0,1,1,1,3,2,3,3,3,2;
  0,1,1,1,3,2,3,3,3,2;
  2,3,2,3,3,4,3,3,7,1;
  0,0,2,0,2,1,2,2,1,3]

private theorem entries : ∀ i j, Model.r10.leftGram i j = G i j := by decide +kernel

private theorem disjoint (a b : J → ℤ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (g : a ⬝ᵥ b = 0) (j : J) : a j = 0 ∨ b j = 0 :=
  mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (ha i) (hb i))).mp g j (Finset.mem_univ _))

private theorem saturated (a b c : J → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (g : a ⬝ᵥ a = a ⬝ᵥ b + a ⬝ᵥ c) (z : b ⬝ᵥ c = 0) (j : J) :
    a j = 0 ∨ b j + c j = 1 := by
  have eq : ∑ i, a i * (a i - (b i + c i)) = 0 := by
    simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    exact sub_eq_zero.mpr g
  have p (i) : 0 ≤ a i * (a i - (b i + c i)) := by
    have := ha i
    have := hb i
    have := hc i
    have := disjoint b c (fun x => (hb x).1) (fun x => (hc x).1) z i
    by_cases e : a i = 0
    · simp [e]
    exact mul_nonneg (ha i).1 (by omega)
  have := mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => p i)).mp eq j (Finset.mem_univ _))
  have := ha j
  omega

private theorem term (a b c d e : ℤ) (f : ℝ → ℕ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (p : a = 0 ∨ d = 0) (q : b = 0 ∨ c = 0) (r : a = 0 ∨ e = 0)
    (s : b = 0 ∨ e = 0) (x : b = 0 ∨ a + d = 1)
    (y : c = 0 ∨ a + e = 1) (z : d = 0 ∨ b + e = 1)
    (l : e ≤ c + d) (n : a + b + c + d + e ≠ 0) :
    (f (((a + b + 2*c + 5*d - 2*e : ℤ) : ℝ) +
      ((4*b + 4*c + 6*d - 2*e : ℤ) : ℝ) * φ) : ℤ) =
      (a*a - a*b - a*c) * f 1 +
      (c*e - c*d) * f (2*φ) + a*b * f (2 + 4*φ) +
      (a*c + d*e - c*d) * f (3 + 4*φ) +
      c*d * f (5 + 8*φ) + b*d * f (6 + 10*φ) := by
  have list : (a,b,c,d,e) = (1,0,0,0,0) ∨ (a,b,c,d,e) = (0,0,1,0,1) ∨
      (a,b,c,d,e) = (1,0,1,0,0) ∨ (a,b,c,d,e) = (1,1,0,0,0) ∨
      (a,b,c,d,e) = (0,0,0,1,1) ∨ (a,b,c,d,e) = (0,0,1,1,1) ∨
      (a,b,c,d,e) = (0,1,0,1,0) := by
    simp only [Prod.mk.injEq]
    by_cases aa : a = 1
    · have dd : d = 0 := p.resolve_left (by omega)
      have ee : e = 0 := r.resolve_left (by omega)
      simp [aa,dd,ee]
      omega
    have aa' : a = 0 := by omega
    by_cases bb : b = 1
    · have cc : c = 0 := q.resolve_left (by omega)
      have ee : e = 0 := s.resolve_left (by omega)
      have dd : d = 1 := by omega
      simp [aa',bb,cc,dd,ee]
    have bb' : b = 0 := by omega
    have ee : e = 1 := by omega
    simp [aa',bb',ee]
    omega
  rcases list with h|h|h|h|h|h|h <;> cases h <;> norm_num

theorem realizes {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (F : Matrix (Fin 10) (SimpleClass C) ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = Model.r10.leftGram)
    (dims : ∀ j, fusionFPDim ℂ j.rep = ∑ i, (F i j : ℝ) * φ ^ rank10.height i) :
    ∃ e, Row.r10.Realizes (C := C) e := by
  have g (i j : Fin 10) : F i ⬝ᵥ F j = G i j :=
    (congrArg (fun B => B i j) gram).trans (entries i j)
  have bin (i : Fin 10) (h : G i i ≤ 3) (j) : 0 ≤ F i j ∧ F i j ≤ 1 := by
    have a := (Evaluation.entry_le F nn i i j).trans ((g i i).le.trans h)
    exact ⟨nn i j, by nlinarith⟩
  have dup (i j : Fin 10) (q : G i i - G j i - (G i j - G j j) = 0) : F i = F j := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g, q]
  have h5 : F 5 = F 2 + F 4 - F 9 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, g]
    decide +kernel
  have h8 : F 8 = F 1 + F 5 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, g]
    decide +kernel
  have h3 := dup 3 1 (by decide)
  have h6 := dup 6 4 (by decide)
  have h7 := dup 7 4 (by decide)
  have dim (j) : fusionFPDim ℂ j.rep =
      ((F 0 j + F 1 j + 2*F 2 j + 5*F 4 j - 2*F 9 j : ℤ) : ℝ) +
      ((4*F 1 j + 4*F 2 j + 6*F 4 j - 2*F 9 j : ℤ) : ℝ) * φ := by
    rw [dims]
    have c : φ^3 = 2 * φ + 1 := by rw [pow_succ, Real.goldenRatio_sq]; nlinarith [Real.goldenRatio_sq]
    simp [rank10,Fin.sum_univ_succ,h3,h6,h7,h8,h5,c,Real.goldenRatio_sq]
    ring
  have u := bin 0 (by decide)
  have v := bin 1 (by decide)
  have w := bin 2 (by decide)
  have x := bin 4 (by decide)
  have y := bin 9 (by decide)
  have l := saturated (F 1) (F 0) (F 4) v u x (by rw [g,g,g]; decide) (g 0 4)
  have m := saturated (F 2) (F 0) (F 9) w u y (by rw [g,g,g]; decide) (g 0 9)
  have t := saturated (F 4) (F 1) (F 9) x v y (by rw [g,g,g]; decide) (g 1 9)
  refine identify Row.r10.dim (fun j : SimpleClass C => fusionFPDim ℂ j.rep) ?_
  intro f
  have term' (j) := term (F 0 j) (F 1 j) (F 2 j) (F 4 j) (F 9 j) f
    (u j) (v j) (w j) (x j) (y j)
    (disjoint _ _ (nn _) (nn _) (g 0 4) j) (disjoint _ _ (nn _) (nn _) (g 1 2) j)
    (disjoint _ _ (nn _) (nn _) (g 0 9) j) (disjoint _ _ (nn _) (nn _) (g 1 9) j)
    (l j) (m j) (t j) (by have a := nn 5 j; rw [h5] at a; exact sub_nonneg.mp a)
    (by
      intro z
      have := nn 0 j
      have := nn 1 j
      have := nn 2 j
      have := nn 4 j
      have := nn 9 j
      have p := fusionFPDim_rep_pos ℂ j
      simp [dim,show F 0 j = 0 by omega,show F 1 j = 0 by omega,show F 2 j = 0 by omega,
        show F 4 j = 0 by omega,show F 9 j = 0 by omega] at p)
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum, Nat.cast_sum]
  unfold dotProduct at g
  simp only [dim,term',Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,g]
  change (∑ i : Fin 7, (f (Row.r10.dim i) : ℤ)) = _
  norm_num [Fin.sum_univ_succ,Row.dim,Row.a,Row.b,G]
  ring

end RankTen
end CatLib.MoritaClassification.HeckeCenter
