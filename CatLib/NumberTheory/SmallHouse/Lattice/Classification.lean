/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:03:29 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Values

/-! # Classification of small houses of real cyclotomic integers -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {x : ℂ} {d : ℝ}

/-- The upper part of Theorem 1.0.5, including the rational endpoint. -/
theorem classification (h : IsCyclotomicInteger (d:ℂ))
    (maximal : ∀ σ : Aut, ‖σ (d:ℂ)‖ ≤ d) (lo : 2 < d) (hi : d ≤ 76/33) : Exceptional d := by
  rcases reduce_420 h maximal lo hi with l|l
  · exact l
  by_cases h5 : (d:ℂ)^2 = 5
  · have v : d^2 = 5 := by exact_mod_cast h5
    exact .inl (.inr (.inl (by rw [← v,Real.sqrt_sq (by linarith)])))
  have s : Small (d:ℂ) := ⟨Complex.conj_ofReal _,by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact lo,fun σ => (maximal σ).trans hi⟩
  exact Lattice.classify s lo l h5

theorem of_mem_ring {n : ℕ} (pos : 0 < n) (m : x ∈ R n) : IsCyclotomicInteger x := by
  have : NeZero n := ⟨pos.ne'⟩
  obtain ⟨w,hw⟩ := Sample.primitive pos.ne'
  refine ⟨n,w,pos,hw,?_⟩
  have sub : R n ≤ Algebra.adjoin ℤ ({w} : Set ℂ) := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨k,_,rfl⟩ := hw.eq_pow_of_pow_eq_one (show z^n = 1 from hz)
    exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton w)) k
  exact sub m

theorem house_attained (h : IsCyclotomicInteger x) :
    ∃ d : ℝ, IsGreatest (Set.range fun σ : Aut => ‖σ x‖) d := by
  obtain ⟨n,pos,m⟩ := conductor h
  have int := integral pos m
  obtain ⟨y,hy,le⟩ := exists_max_image (orbit x) (fun z => ‖z‖)
    ⟨x,(mem_orbit int).mpr ⟨AlgEquiv.refl,rfl⟩⟩
  obtain ⟨τ,rfl⟩ := (mem_orbit int).mp hy
  refine ⟨_,⟨τ,rfl⟩,?_⟩
  rintro _ ⟨σ,rfl⟩
  exact le _ ((mem_orbit int).mpr ⟨σ,rfl⟩)

/-- Theorem 1.0.5 for the house, including a separate case for two. -/
theorem real_house (h : IsCyclotomicInteger x) (real : conj x = x)
    (house : IsGreatest (Set.range fun σ : Aut => ‖σ x‖) d) (hi : d ≤ 76/33) :
    (∃ n : ℕ, 2 ≤ n ∧ d = 2*Real.cos (Real.pi/n)) ∨ d = 2 ∨ (2 < d ∧ Exceptional d) := by
  obtain ⟨n,pos,m⟩ := conductor h
  obtain ⟨τ,e⟩ := house.1
  change ‖τ x‖ = d at e
  have l := aut_mem m τ
  have r := (conj_comm pos m τ).trans (congrArg τ real)
  have eq : (d:ℂ) = τ x ∨ (d:ℂ) = -(τ x) := by
    have t := norm_sq_cast pos m τ
    rw [real,map_mul,← sq,e,Complex.ofReal_pow] at t
    exact sq_eq_sq_iff_eq_or_eq_neg.mp t
  have mem : (d:ℂ) ∈ R n := by
    rcases eq with f|f
    · rwa [f]
    rw [f]
    exact neg_mem l
  have max (σ : Aut) : ‖σ (d:ℂ)‖ ≤ d := by
    have le := house.2 (show ‖σ (τ x)‖ ∈ Set.range fun σ : Aut => ‖σ x‖ from ⟨τ.trans σ,rfl⟩)
    rcases eq with f|f
    · rwa [f]
    rwa [f,map_neg,norm_neg]
  have c := of_mem_ring pos mem
  rcases lt_trichotomy d 2 with p|p|p
  · exact .inl (house_cos c (by rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((norm_nonneg _).trans_eq e)]) max p)
  · exact .inr (.inl p)
  exact .inr (.inr ⟨p,classification c max p hi⟩)


/-- The endpoint two is attained and requires a separate alternative
when the cosine denominator must be a finite positive integer. -/
theorem two_endpoint :
    IsCyclotomicInteger (2:ℂ) ∧ IsGreatest (Set.range fun σ : Aut => ‖σ (2:ℂ)‖) 2 ∧
    ∀ n : ℕ, 0 < n → 2*Real.cos (Real.pi/n) < 2 := by
  refine ⟨of_mem_ring (by decide : 0 < 1) (by simp),⟨⟨AlgEquiv.refl,by norm_num⟩,?_⟩,?_⟩
  · rintro _ ⟨σ,rfl⟩
    change ‖σ 2‖ ≤ 2
    rw [map_ofNat]
    norm_num
  intro n hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (div_le_self Real.pi_pos.le one) (by positivity : 0 < Real.pi/n)
  rw [Real.cos_zero] at e
  linarith

end CatLib.CyclotomicMean
