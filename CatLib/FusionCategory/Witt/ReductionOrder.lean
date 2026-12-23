/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:37:47 +08:00
-/
module

public import CatLib.FusionCategory.Witt.WeakReduction
public import CatLib.FusionCategory.Grading.TwoPrimeCentralizer

/-! # Square factors in integral Witt reductions -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

/-- Along a sequence of étale condensations, the dimension drops by a
square of an integer if the original category is integral. -/
theorem Reduces.dimension_factor (r : Reduces X Y) (i : IsIntegralFusion (C := X.C) k) :
    ∃ m : ℕ, fusionGlobalFPDim (C := X.C) k = fusionGlobalFPDim (C := Y.C) k * (m : ℝ)^2 := by
  induction r with
  | refl => exact ⟨1,by simp⟩
  | @tail Z W s t ih =>
    cases t with
    | condense A h _ =>
      obtain ⟨m,dim⟩ := ih
      let := LocalModules.braidedFusion k A h
      let := (LocalModules.braidedFusion k A h).rigid
      obtain ⟨d,hd⟩ := Reduces.integral s i A
      have pos := fusionFPDim_pos_of_nonzero k A h.not_isZero
      have e := (eq_div_iff (by positivity : fusionFPDim k A ^ 2 ≠ 0)).mp
        (LocalModules.globalFPDim k A h Z.nd)
      have a : (d.natAbs : ℝ) = fusionFPDim k A := by
        rw [Nat.cast_natAbs,Int.cast_abs,← hd,abs_of_pos pos]
      refine ⟨d.natAbs*m,?_⟩
      rw [dim,← e,Nat.cast_mul,a,mul_pow,mul_assoc]

/-- A square prime power remains a square power of the same prime. -/
theorem Reduces.square_prime_power (r : Reduces X Y) (i : IsIntegralFusion (C := X.C) k)
    {p n : ℕ} (hp : p.Prime) (d : fusionGlobalFPDim (C := X.C) k = ((p^(n*2) : ℕ) : ℝ)) :
    ∃ j : ℕ, fusionGlobalFPDim (C := Y.C) k = ((p^(j*2) : ℕ) : ℝ) := by
  obtain ⟨m,dim⟩ := r.dimension_factor i
  obtain ⟨N,_,e⟩ := (r.integral i).globalFPDim_nat
  rw [d,e] at dim
  have a : p^(n*2) = N*m^2 := by exact_mod_cast dim
  have b : m ∣ p^n := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [← pow_mul,a]; exact dvd_mul_left ..)
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow hp).mp b
  refine ⟨n-l,e.trans (congrArg Nat.cast ?_)⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero l hp.ne_zero))
  rw [← a,← pow_mul,← pow_add,← add_mul,Nat.sub_add_cancel hl]

/-- An integral nondegenerate category of squarefree dimension admits no
proper connected étale condensation. -/
theorem anisotropic_of_squarefree (i : IsIntegralFusion (C := X.C) k)
    {n : ℕ} (hn : Squarefree n) (d : fusionGlobalFPDim (C := X.C) k = n) :
    IsCompletelyAnisotropic k X.C := by
  rw [anisotropic_iff_terminal]
  intro Y s
  have r : Reduces X Y := .tail .refl s
  obtain ⟨m,h⟩ := r.dimension_factor i
  obtain ⟨l,_,e⟩ := (r.integral i).globalFPDim_nat
  rw [d,e] at h
  have a : n = l*m^2 := by exact_mod_cast h
  have one : m = 1 := Nat.isUnit_iff.mp (hn m (by rw [a,sq]; exact dvd_mul_left ..))
  rw [one,Nat.cast_one,one_pow,mul_one] at h
  have lt := s.height_lt
  rw [Model.height,Model.height,d,e,h] at lt
  exact lt_irrefl _ lt

end CatLib.Witt
