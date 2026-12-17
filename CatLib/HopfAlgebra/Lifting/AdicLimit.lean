/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:22:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Congruence
public import Mathlib.RingTheory.AdicCompletion.Basic

/-! # Passing to a limit of approximate solutions

For a finite free module over a complete ring, limits are constructed
coordinate by coordinate. A compatible sequence of linear maps then has
a linear limit, and identities stable under congruence pass to it.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {t : R}

theorem congruent_iff (n : ℕ) (x y : M) :
    Congruent (t^n) x y ↔ x ≡ y [SMOD (Ideal.span {t}) ^ n • (⊤ : Submodule R M)] := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [Congruent, eq_comm]

variable [IsAdicComplete (Ideal.span {t}) R] {ι : Type*}

theorem eq_of_congruent (b : Basis ι R M) {x y : M}
    (h : ∀ n : ℕ, Congruent (t^(n+1)) x y) : x = y := by
  apply b.ext_elem_iff.mpr
  intro i
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})).mpr
  intro n
  exact (congruent_iff n _ _).mp (((h n).weaken (pow_dvd_pow t (Nat.le_succ n))).map (b.coord i))

theorem exists_limit [Finite ι] (b : Basis ι R M) (f : ℕ → M)
    (h : ∀ n : ℕ, Congruent (t^(n+1)) (f n) (f (n+1))) :
    ∃ x : M, ∀ n : ℕ, Congruent (t^(n+1)) x (f n) := by
  have compat {m n : ℕ} (hmn : m ≤ n) : Congruent (t^m) (f m) (f n) := by
    induction n, hmn using Nat.le_induction with
    | base => exact .refl _
    | succ n hn ih => exact ih.trans ((h n).weaken (pow_dvd_pow t (Nat.le_succ_of_le hn)))
  have coord (i : ι) : ∃ x : R, ∀ n : ℕ, Congruent (t^(n+1)) x (b.coord i (f n)) := by
    obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := Ideal.span {t}) (fun n => b.coord i (f n))
      fun hmn => (congruent_iff _ _ _).mp ((compat hmn).map _)
    exact ⟨x, fun n => (((congruent_iff _ _ _).mpr (hx (n+1))).symm).trans
      ((h n).symm.map (b.coord i))⟩
  choose x hx using coord
  refine ⟨b.equivFun.symm x, fun n => ?_⟩
  choose y hy using fun i => hx i n
  refine ⟨b.equivFun.symm y, ?_⟩
  apply b.equivFun.injective
  rw [map_sub, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact funext hy

/-- Iterate a one-step lifting theorem and retain each precision in
the limit. The predicate P includes agreement on the special fiber. -/
theorem lift_by_iteration [Finite ι] (b : Basis ι R N)
    (P : R → (M →ₗ[R] N) → Prop)
    (initial : ∃ d, P t d)
    (step : ∀ (n : ℕ) d, P (t^(n+1)) d → ∃ g, P (t^(n+2)) g ∧
      ∀ x, Congruent (t^(n+1)) (g x) (d x)) :
    ∃ d : M →ₗ[R] N, ∀ n : ℕ, ∃ g, P (t^(n+1)) g ∧
      ∀ x, Congruent (t^(n+1)) (d x) (g x) := by
  obtain ⟨d,hd⟩ := initial
  let W (n : ℕ) := {g // P (t^(n+1)) g}
  choose g hg hc using step
  let f : ∀ n, W n := Nat.rec (motive := W) ⟨d, by simpa using hd⟩
    (fun n a => ⟨g n a.1 a.2, hg n a.1 a.2⟩)
  have compat (x : M) (n : ℕ) : Congruent (t^(n+1)) ((f n).1 x) ((f (n+1)).1 x) :=
    (hc n (f n).1 (f n).2 x).symm
  choose F hF using fun x => exists_limit b (fun n => (f n).1 x) (compat x)
  have add (x y : M) : F (x+y) = F x + F y := by
    refine eq_of_congruent (t := t) b fun n => (hF _ n).trans ?_
    rw [map_add]
    exact ((hF x n).add (hF y n)).symm
  have smul (a : R) (x : M) : F (a • x) = a • F x := by
    refine eq_of_congruent (t := t) b fun n => (hF _ n).trans ?_
    rw [map_smul]
    exact (hF x n).symm.map (a • LinearMap.id)
  exact ⟨⟨⟨F, add⟩,smul⟩, fun n => ⟨(f n).1, (f n).2, fun x => hF x n⟩⟩

end CatLib.HopfLifting
