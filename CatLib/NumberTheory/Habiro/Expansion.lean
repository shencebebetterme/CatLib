/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Injectivity
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Power substitutions in the Habiro ring
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing

open Polynomial IdealCompletion

variable {R : Type*} [CommRing R]

theorem qPochhammer_dvd_expand (m n : ℕ) :
    qPochhammer (X : R[X]) n ∣ Polynomial.expand R m (qPochhammer X n) := by
  rw [map_qPochhammer, Polynomial.expand_X]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  rw [← pow_mul, mul_comm m, pow_mul]
  exact one_sub_dvd_one_sub_pow _ m

theorem expand_preserves (m n : ℕ) :
    qPochhammerIdeal R n ≤ Ideal.comap (Polynomial.expand R m).toRingHom (qPochhammerIdeal R n) :=
  Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| Ideal.mem_comap.mpr <|
    Ideal.mem_span_singleton.mpr (qPochhammer_dvd_expand m n)

/-- Substitution `q ↦ q ^ m` induces an endomorphism of the completion. -/
def expand (m : ℕ) : HabiroRing R →+* HabiroRing R :=
  IdealCompletion.map _ (expand_preserves m)

theorem proj_expand (m : ℕ) {n : ℕ} {x : HabiroRing R} {p : R[X]}
    (hp : proj n x = Ideal.Quotient.mk _ p) :
    proj n (expand m x) = Ideal.Quotient.mk _ (Polynomial.expand R m p) :=
  IdealCompletion.proj_map _ (expand_preserves m) hp

theorem eval_expand {A : Type*} [CommRing A] [Algebra R A] {z : A}
    (hz : IsOfFinOrder z) (m : ℕ) (x : HabiroRing R) :
    eval z hz (expand m x) = eval (z ^ m) hz.pow x := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x (max (orderOf z) (orderOf (z ^ m)))
  rw [eval_eq_aeval hz (le_max_left _ _) (proj_expand m hp),
    eval_eq_aeval hz.pow (le_max_right _ _) hp, Polynomial.expand_aeval]

theorem expand_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (expand (R := ℤ) m) := by
  intro x y h
  refine eq_of_forall_eval_eq fun ζ hζ => ?_
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq ζ hm
  rw [← eval_expand (hζ.of_pow hm.ne') m x, ← eval_expand (hζ.of_pow hm.ne') m y, h]

end CatLib.HabiroRing
