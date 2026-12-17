/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Invertibles

/-! # Dimension list of the rank-twelve action

Two binary pairs and four single rows suffice to recover evaluation
dimensions. Each pair contributes the quadratic form x² + y² − xy, which
counts the union of its supports. These contributions and the four norms
sum to twelve, proving that the six supports form a partition.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter.RankTwelve
open CategoryTheory MonoidalCategory Actions Matrix
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096

private def G : Matrix (Fin 12) (Fin 12) ℤ := !![
  2,1,0,0,0,0,0,0,0,0,0,0;
  1,3,0,0,0,0,0,0,0,0,0,0;
  0,0,1,0,0,0,0,0,1,0,0,0;
  0,0,0,1,0,0,0,0,0,1,0,0;
  0,0,0,0,1,1,0,0,1,0,0,0;
  0,0,0,0,1,1,0,0,1,0,0,0;
  0,0,0,0,0,0,1,1,0,1,0,0;
  0,0,0,0,0,0,1,1,0,1,0,0;
  0,0,1,0,1,1,0,0,2,0,0,0;
  0,0,0,1,0,0,1,1,0,2,0,0;
  0,0,0,0,0,0,0,0,0,0,2,1;
  0,0,0,0,0,0,0,0,0,0,1,3]

private theorem gram_eq : Model.r12.leftGram = G := by
  ext i j
  revert i j
  decide +kernel

private def E (a b c d e f g h : ℤ) :=
  a*a + b*b - a*b + (c*c + d*d - c*d) + e*e + f*f + g*g + h*h

private theorem cost (a b c d e f g h : ℤ)
    (nz : a = 0 → b = 0 → c = 0 → d = 0 → e = 0 → f = 0 → g = 0 → h = 0 → False) :
    1 ≤ E a b c d e f g h := by
  have m (x y : ℤ) : 0 ≤ x*x + y*y - x*y ∧
      (x*x + y*y - x*y = 0 → x = 0 ∧ y = 0) := by
    constructor
    · nlinarith [sq_nonneg (x-y)]
    · intro q
      constructor <;> nlinarith [sq_nonneg (x-y)]
  unfold E
  have ec (x : ℤ) : 0 ≤ x*x ∧ (x*x = 0 → x = 0) := ⟨mul_self_nonneg _,mul_self_eq_zero.mp⟩
  have := m a b
  have := m c d
  have := ec e
  have := ec f
  have := ec g
  have := ec h
  by_contra t
  apply nz <;> omega

private theorem term (a b c d e f g h : ℤ) (v : ℝ → ℕ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1)
    (hg : g = 0 ∨ g = 1) (hh : h = 0 ∨ h = 1) (one : E a b c d e f g h = 1) :
    (v (a + b * φ + c * (2 + 3*φ) + d * (3 + 5*φ) + e * (1 + 3*φ) +
      f * (3 + 4*φ) + g * (3 + 4*φ) + h * (4 + 7*φ)) : ℤ) =
    (a*a-a*b) * v 1 + (b*b-a*b) * v φ + a*b * v (1 + φ) +
    (c*c-c*d) * v (2 + 3*φ) + (d*d-c*d) * v (3 + 5*φ) + c*d * v (5 + 8*φ) +
    e*e * v (1 + 3*φ) + f*f * v (3 + 4*φ) + g*g * v (3 + 4*φ) + h*h * v (4 + 7*φ) := by
  have m (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
      0 ≤ x*x + y*y - x*y ∧ (x*x + y*y - x*y = 0 ↔ x = 0 ∧ y = 0) := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide
  have sq (x : ℤ) (hx : x = 0 ∨ x = 1) : x*x = x := by rcases hx with rfl|rfl <;> decide
  unfold E at one
  rw [sq e he,sq f hf,sq g hg,sq h hh] at one
  have p := m _ _ ha hb
  have q := m _ _ hc hd
  by_cases x : a*a + b*b - a*b ≠ 0
  · obtain ⟨rfl,rfl⟩ := q.2.mp (by omega)
    have z : e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := z
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | norm_num
  obtain ⟨rfl,rfl⟩ := p.2.mp (not_ne_iff.mp x)
  by_cases y : c*c + d*d - c*d ≠ 0
  · have z : e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := z
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
      first | contradiction | norm_num [show (2 + 3*φ) + (3 + 5*φ) = 5 + 8*φ by ring]
  obtain ⟨rfl,rfl⟩ := q.2.mp (not_ne_iff.mp y)
  have list : (e,f,g,h) = (1,0,0,0) ∨ (e,f,g,h) = (0,1,0,0) ∨
      (e,f,g,h) = (0,0,1,0) ∨ (e,f,g,h) = (0,0,0,1) := by
    simp only [Prod.mk.injEq]
    omega
  rcases list with t|t|t|t <;> cases t <;> norm_num

theorem realizes {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (n : Fintype.card (SimpleClass C) = 12)
    (F : Matrix (Fin 12) (SimpleClass C) ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = Model.r12.leftGram)
    (dims : ∀ j, fusionFPDim ℂ j.rep = ∑ i, (F i j : ℝ) * φ ^ rank12.height i) :
    ∃ e, Row.r12.Realizes (C := C) e := by
  have g (i j) : F i ⬝ᵥ F j = G i j := congrArg (fun B => B i j) (gram.trans gram_eq)
  have bin (i) (h : G i i ≤ 3) (j) : F i j = 0 ∨ F i j = 1 := by
    have a := (Evaluation.entry_le F nn i i j).trans ((g i i).le.trans h)
    have := nn i j
    have : F i j ≤ 1 := by nlinarith
    omega
  have h5 : F 5 = F 4 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,g]
    decide +kernel
  have h7 : F 7 = F 6 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,g]
    decide +kernel
  have h8 : F 8 = F 2 + F 4 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have h9 : F 9 = F 3 + F 6 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have dim (j) : fusionFPDim ℂ j.rep = F 0 j + F 1 j * φ +
      F 10 j * (2 + 3*φ) + F 11 j * (3 + 5*φ) + F 2 j * (1 + 3*φ) +
      F 3 j * (3 + 4*φ) + F 4 j * (3 + 4*φ) + F 6 j * (4 + 7*φ) := by
    have z : φ^3 = 2*φ + 1 := by rw [pow_succ, Real.goldenRatio_sq]; nlinarith [Real.goldenRatio_sq]
    have w : φ^4 = 3*φ + 2 := by rw [pow_succ,z]; nlinarith [Real.goldenRatio_sq]
    have u : φ^5 = 5*φ + 3 := by rw [pow_succ,w]; nlinarith [Real.goldenRatio_sq]
    rw [dims]
    simp [rank12,Fin.sum_univ_succ,h5,h7,h8,h9,u,w,z,Real.goldenRatio_sq]
    ring
  let W (j) := E (F 0 j) (F 1 j) (F 10 j) (F 11 j) (F 2 j) (F 3 j) (F 4 j) (F 6 j)
  have en (j) : 0 ≤ W j - 1 := by
    apply sub_nonneg.mpr
    apply cost
    intro a b c d e f g h
    have t := fusionFPDim_rep_pos ℂ j
    simp [dim,a,b,c,d,e,f,g,h] at t
  unfold dotProduct at g
  have zero : ∑ j, (W j - 1) = 0 := by
    simp only [W,E, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,n,g]
    decide +kernel
  have eq (j) := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => en i)).mp
    zero j (Finset.mem_univ _))
  refine identify Row.r12.dim (fun j : SimpleClass C => fusionFPDim ℂ j.rep) ?_
  intro v
  have term' (j) := term _ _ _ _ _ _ _ _ v
    (bin 0 (by decide) j) (bin 1 (by decide) j) (bin 10 (by decide) j) (bin 11 (by decide) j)
    (bin 2 (by decide) j) (bin 3 (by decide) j) (bin 4 (by decide) j) (bin 6 (by decide) j)
    (eq j)
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum,Nat.cast_sum]
  simp only [dim,term',Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,g]
  change (∑ i : Fin 12, (v (Row.r12.dim i) : ℤ)) = _
  norm_num [Fin.sum_univ_succ,Row.dim,Row.a,Row.b,G]
  ring

end CatLib.MoritaClassification.HeckeCenter.RankTwelve
