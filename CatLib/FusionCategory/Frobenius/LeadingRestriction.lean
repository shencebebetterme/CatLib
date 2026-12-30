/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:45:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerCharacters

/-! # Leading eigenvalues through an injection

A map that detects eigenvectors in the quotient above a given radius
identifies the entire generalized eigenspace at every such eigenvalue.
In particular this retains algebraic multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000


variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : End ℂ V} {U : End ℂ W} {i : V →ₗ[ℂ] W} {R : ℝ} {l : ℂ}

theorem power_mod_range (comm : ∀ v, U (i v) = i (T v)) {w : W}
    (m : U w - l • w ∈ range i) (n : ℕ) :
    (U ^ n) w - l^n • w ∈ range i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := (range i).smul_mem (l^n) m
    have b : U ((U^n) w - l^n • w) ∈ range i := by
      obtain ⟨v,e⟩ := ih
      exact ⟨T v,by rw [← e,comm]⟩
    rw [pow_succ' U,End.mul_apply,pow_succ l,← smul_smul]
    rw [map_sub,map_smul] at b
    rw [smul_sub] at a
    have e := (range i).add_mem b a
    rwa [sub_add_sub_cancel] at e

theorem leading_of_injection [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (inj : Function.Injective i) (comm : ∀ v, U (i v) = i (T v))
    (h : ∀ l : ℂ, R ≤ ‖l‖ → ∀ w, U w - l • w ∈ range i → w ∈ range i) :
    T.charpoly.roots.filter (fun z => R ≤ ‖z‖) =
      U.charpoly.roots.filter (fun z => R ≤ ‖z‖) := by
  classical
  apply Multiset.ext.mpr
  intro l
  rw [Multiset.count_filter,Multiset.count_filter]
  by_cases large : R ≤ ‖l‖
  swap
  · simp [large]
  rw [ite_eq_left large,ite_eq_left large,Polynomial.count_roots,Polynomial.count_roots,
    ← finrank_maxGenEigenspace_eq,← finrank_maxGenEigenspace_eq]
  have p (n : ℕ) (v : V) : ((U - l • 1)^n) (i v) = i (((T - l • 1)^n) v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' (T - l • 1),End.mul_apply,End.mul_apply,ih,
        LinearMap.sub_apply,LinearMap.sub_apply,comm,LinearMap.smul_apply,LinearMap.smul_apply,End.one_apply,End.one_apply,
        map_sub,map_smul]
  have eq : (T.maxGenEigenspace l).map i = U.maxGenEigenspace l := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨n,e⟩ := (T.mem_maxGenEigenspace l v).mp hv
      exact (U.mem_maxGenEigenspace l _).mpr ⟨n,by rw [p,e,map_zero]⟩
    intro hw
    obtain ⟨n,e⟩ := (U.mem_maxGenEigenspace l _).mp hw
    have aux : ∀ (k : ℕ) (y : W), ((U - l • 1)^k) y = 0 → y ∈ range i := by
      intro k
      induction k with
      | zero => simp only [pow_zero,End.one_apply]; rintro _ rfl; exact (range i).zero_mem
      | succ k ih =>
        intro y he
        rw [pow_succ,End.mul_apply] at he
        apply h l large
        simpa only [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply] using ih _ he
    obtain ⟨v,rfl⟩ := aux n w e
    refine ⟨v,(T.mem_maxGenEigenspace l v).mpr ⟨n,inj ?_⟩,rfl⟩
    rw [← p,e,map_zero]
  rw [← eq]
  exact (Submodule.equivMapOfInjective i inj (T.maxGenEigenspace l)).finrank_eq

end CatLib.Frobenius.External.Companion
