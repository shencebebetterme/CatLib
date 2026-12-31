/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:34:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralScalars

/-! # Transport of generalized weights by bilinear maps -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

theorem step (h : (S - a • 1) x ∈ S.maxGenEigenspace a) : x ∈ S.maxGenEigenspace a := by
  obtain ⟨k,hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp h
  exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨k+1,by rw [pow_succ,End.mul_apply,hk]⟩

theorem image {k : ℕ} (h : ((S - a • 1)^k) x = 0) : ((S - a • 1)^k) (S x) = 0 := by
  have c : Commute (S - a • 1) S :=
    (Commute.refl S).sub_left ((Commute.one_left S).smul_left a)
  rw [← End.mul_apply,(c.pow_left k).eq,End.mul_apply,h,map_zero]

theorem product_aux (B : V →ₗ[ℂ] W →ₗ[ℂ] E)
    (h : ∀ v w, R (B v w) = B (S v) (T w)) (k l : ℕ)
    (u : ((S - a • 1)^k) x = 0) (v : ((T - b • 1)^l) y = 0) :
    B x y ∈ R.maxGenEigenspace (a*b) := by
  induction k generalizing x y l with
  | zero =>
    rw [pow_zero,End.one_apply] at u
    simp [u]
  | succ k ih =>
    induction l generalizing y with
    | zero =>
      rw [pow_zero,End.one_apply] at v
      simp [v]
    | succ l j =>
      apply step
      have t : (R - (a*b) • 1) (B x y) =
          B ((S - a • 1) x) (T y) + a • B x ((T - b • 1) y) := by
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,h,
          map_sub,map_smul,smul_sub,mul_smul]
        abel
      rw [t]
      exact Submodule.add_mem _ (ih (l+1) (by rwa [← End.mul_apply,← pow_succ]) (image v))
        (Submodule.smul_mem _ _ (j (by rwa [← End.mul_apply,← pow_succ])))

theorem product (B : V →ₗ[ℂ] W →ₗ[ℂ] E) (h : ∀ v w, R (B v w) = B (S v) (T w))
    (u : x ∈ S.maxGenEigenspace a) (v : y ∈ T.maxGenEigenspace b) :
    B x y ∈ R.maxGenEigenspace (a*b) := by
  obtain ⟨k,hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp u
  obtain ⟨l,hl⟩ := (End.mem_maxGenEigenspace _ _ _).mp v
  exact product_aux B h k l hk hl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

/-- The multiplicative real weight operator, also on a nondiagonalizable system. -/
def radial (S : End ℂ V) := grade (fun z => (‖z‖ : ℂ)) S

theorem radial_apply (h : x ∈ S.maxGenEigenspace a) :
    radial S x = (‖a‖ : ℂ) • x := grade_apply _ h

theorem multiply (B : V →ₗ[ℂ] W →ₗ[ℂ] E) (h : ∀ v w, R (B v w) = B (S v) (T w))
    (x : V) (y : W) : radial R (B x y) = B (radial S x) (radial T y) := by
  refine cases S (fun x => radial R (B x y) = B (radial S x) (radial T y))
    ?_ (by simp) (fun x z hx hz => by simp only [map_add,LinearMap.add_apply,hx,hz]) x
  intro a u hu
  refine cases T (fun y => radial R (B u y) = B (radial S u) (radial T y))
    ?_ (by simp) (fun y z hy hz => by simp only [map_add,hy,hz]) y
  intro b v hv
  rw [radial_apply (product B h hu hv),radial_apply hu,radial_apply hv,norm_mul,
    Complex.ofReal_mul,mul_smul,map_smul B,LinearMap.smul_apply,map_smul]

theorem pure : radial S = 1 ↔ ∀ a, S.HasEigenvalue a → ‖a‖ = 1 := by
  unfold radial
  simpa only [one_smul,Complex.ofReal_eq_one] using
    grade_eq (S := S) (fun z => (‖z‖ : ℂ)) 1

theorem pure_det (h : radial S = 1) : ‖LinearMap.det S‖ = 1 := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  suffices ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ = 1) → ‖s.prod‖ = 1 from
    this _ fun a e => pure.mp h a (root.mpr e)
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro q
    rw [Multiset.prod_cons,norm_mul,q a (Multiset.mem_cons_self ..),
      ih (fun x hx => q x (Multiset.mem_cons_of_mem hx)),one_mul]

end Spectrum

end CatLib.Frobenius.Growth
