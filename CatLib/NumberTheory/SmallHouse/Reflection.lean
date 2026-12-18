/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:36:45 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Defect

/-! # The reflected translates at eleven -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m : ℕ} {x w b : ℂ} {a : Fin 11 → ℂ}

theorem Sample.defect_difference (A : Sample (m*11)) (hm : 0 < m) (hd : ¬ 11 ∣ m)
    (hw : IsPrimitiveRoot w 11) (ha : ∀ i, a i ∈ R m)
    (f : ∀ F : ℂ → ℝ, ∑ i, F (a i) = F b + 5*F (b-conj b) + 5*F 0)
    (unit : IsOfFinOrder (b-conj b)) :
    A.mass (eval w a - eval w (conj ∘ a)) = 11 := by
  let c := b-conj b
  let d (i) := a i-conj (a i)
  have e : eval w a - eval w (conj ∘ a) = eval w d := by
    simp [eval,d,mul_sub,sum_sub_distrib]
  have g (F : ℂ → ℝ) : ∑ i, F (d i) = F c + 5*F (2*c) + 5*F 0 := by
    have h := f (fun z => F (z-conj z))
    rw [map_sub,starRingEnd_self_apply,map_zero,sub_zero,
      show b-conj b-(conj b-b) = 2*c by unfold c; ring] at h
    exact h
  have t := A.defect_mass hm hd hw (fun i => sub_mem (ha i) (conj_mem (ha i))) g
  rw [show c-2*c = -c by ring,A.mass_neg,A.mass_torsion unit] at t
  have four : A.mass (2*c) = 4 := by
    apply A.mass_value
    intro σ
    rw [map_mul,map_ofNat,norm_mul,torsion_norm unit]
    norm_num
  rw [e]
  linarith

theorem Small.reflection (small : Small x) (hm : 0 < m) (hd : ¬ 11 ∣ m)
    (hx : x ∈ R (m*11)) (hw : IsPrimitiveRoot w 11) (ha : ∀ i, a i ∈ R m)
    (e : x = eval w a) : ∃ τ : Aut, τ x = eval w (conj ∘ a) := by
  obtain ⟨τ,l⟩ := fresh_cover hm (by decide) hd hw ha e 10 (by decide) (by decide)
  refine ⟨τ,?_⟩
  have q : w^10 = conj w := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one (by decide))]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hw.pow_eq_one)
  rw [← show conj (τ x) = τ x by rw [conj_comm (by omega) hx,small.real],l,q]
  simp [eval]

theorem Small.reflected_bound (small : Small x) (hm : 0 < m) (hx : x ∈ R m)
    (mb : b ∈ R m) (ub : IsOfFinOrder b) (uc : IsOfFinOrder (b-conj b))
    (τ : Aut) (e : x + τ x = b + conj b) (σ : Aut) : ‖σ (x - τ x)‖ ^ 2 ≤ 9 := by
  have r (ρ : Aut) : conj (ρ x) = ρ x := by rw [conj_comm hm hx,small.real]
  have l := abs_le.mp ((Complex.abs_re_le_norm _).trans (small.bound σ))
  have v := abs_le.mp ((Complex.abs_re_le_norm _).trans (small.bound (τ.trans σ)))
  change -(76/33:ℝ) ≤ (σ (τ x)).re ∧ (σ (τ x)).re ≤ 76/33 at v
  have eq := congrArg Complex.re (congrArg σ e)
  rw [map_add,map_add,← conj_comm hm mb σ,Complex.add_re,Complex.add_re,Complex.conj_re] at eq
  have t := Harmonic.sq_coords (torsion_norm uc σ)
  rw [map_sub,← conj_comm hm mb σ,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im] at t
  have mag : (2*(σ b).re)^2 = 3 := by linarith [Harmonic.sq_coords (torsion_norm ub σ)]
  have big : (σ b).re < -5/6 ∨ 5/6 < (σ b).re := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  have le : |(σ x).re-(σ (τ x)).re| ≤ 3 := by
    rw [abs_le]
    rcases big with h|h <;> constructor <;> linarith
  have real : conj (σ (x-τ x)) = σ (x-τ x) := by
    rw [map_sub,map_sub,r,show conj (σ (τ x)) = σ (τ x) from r (τ.trans σ)]
  rw [← Complex.conj_eq_iff_re.mp real,Complex.norm_real,Real.norm_eq_abs,map_sub,Complex.sub_re]
  exact (pow_le_pow_left₀ (abs_nonneg _) le 2).trans_eq (by norm_num)


theorem Small.paired_eleven (small : Small x) (hm : 0 < m) (hd : ¬ 11 ∣ m)
    (hx : x ∈ R (m*11)) (hw : IsPrimitiveRoot w 11) (ha : ∀ i, a i ∈ R m)
    (e : x = eval w a) (A : Sample (m*11)) (mass : A.mass x < 23/6)
    (card : (supportOf a).card = 6) :
    Harmonic.Paired (supportOf a) (fun i => w^i.val) a := by
  have root (i : Fin 11) : (w^i.val)^11 = 1 := by rw [pow_right_comm,hw.pow_eq_one,one_pow]
  have inj : Function.Injective (fun i : Fin 11 => w^i.val) :=
    fun i j h => Fin.ext (hw.pow_inj i.isLt j.isLt h)
  rcases pairing_or_defect root inj (by simp) card
    (fun k hk ok => (small.translates hm (by decide) hd hx hw ha e k hk ok).1) with l|⟨z,l⟩
  · exact l
  obtain ⟨τ,eq⟩ := small.reflection hm hd hx hw ha e
  obtain ⟨ub,uc⟩ := A.defect_units hm hd hw ha card z l (e ▸ mass)
  have sum : x + τ x = a 0 + conj (a 0) := by
    rw [eq,e,eval,eval,← sum_add_distrib,sum_eq_single_of_mem 0 (mem_univ _)]
    · simp
    intro i _ ne
    rw [Function.comp_apply,← mul_add]
    by_cases nz : a i = 0
    · simp [nz]
    rw [l i (mem_filter.mpr ⟨mem_univ _,nz⟩) ne,map_sub,starRingEnd_self_apply]
    ring
  have high := A.defect_difference hm hd hw ha (defect_sum card z l) uc
  rw [← e,← eq] at high
  have low := A.mass_le (small.reflected_bound A.pos hx (ring_mono (dvd_mul_right _ _) (ha 0))
    ub uc τ sum)
  linarith

end CatLib.CyclotomicMean
