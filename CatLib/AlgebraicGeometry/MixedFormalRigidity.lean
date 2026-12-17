/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:18:05 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MixedSmallExtension
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-! # Lifting through a complete local base without a coefficient field

Use the mixed-characteristic small extension theorem at successive
powers of the kernel of the residue map. In the orbit problem there is
a distinguished integral parameter (the identity gauge) supplying the
initial approximation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.LiftsResidueTangents

variable {R k A B : Type} [CommRing R] [Field k] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra R k]
    (x : R →ₐ[R] k) (surj : Function.Surjective x)

local notation "𝔪" => RingHom.ker x

abbrev reduce {m n : ℕ} (h : m ≤ n) :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := 𝔪) h)

abbrev modPow (n : ℕ) := Ideal.Quotient.mkₐ R ((𝔪) ^ n)

def residue (n : ℕ) (hn : n ≠ 0) : (R ⧸ 𝔪 ^ n) →ₐ[R] k :=
  Ideal.Quotient.liftₐ _ x (Ideal.pow_le_self hn)

theorem residue_reduce {m n : ℕ} (h : m ≤ n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (residue x m hm).comp (reduce x h) = residue x n hn := by
  apply AlgHom.ext
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

include surj in
theorem small {n : ℕ} (hn : n ≠ 0) :
    ResidueKernel (reduce x n.le_succ).toRingHom
      ((residue x n hn).comp (reduce x n.le_succ)).toRingHom := by
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := surj a
    exact ⟨modPow x (n+1) b,rfl⟩
  · intro u v hu hv
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ 𝔪 := hu
    have hb : b ∈ (𝔪) ^ n := Ideal.Quotient.eq_zero_iff_mem.mp hv
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,pow_succ']
    exact Ideal.mul_mem_mul ha hb

variable [Algebra.FormallySmooth R B] {f : A →ₐ[R] B} {base : B →ₐ[R] R}

include surj

/-- Every point congruent to the distinguished image lifts through the
parameter space in the complete ring. -/
theorem formal_lift [IsAdicComplete (𝔪) R]
    (ht : LiftsResidueTangents f (x.comp base)) (p : A →ₐ[R] R)
    (hp : x.comp p = (x.comp base).comp f) :
    ∃ u : B →ₐ[R] R, x.comp u = x.comp base ∧ u.comp f = p := by
  let L (n : ℕ) := {g : B →ₐ[R] ((R ⧸ 𝔪 ^ n)) //
    g.comp f = (modPow x n).comp p ∧
      ∀ hn : n ≠ 0, (residue x n hn).comp g = x.comp base}
  have h0 : Subsingleton ((R ⧸ 𝔪 ^ 0)) := by simp
  let init : L 0 := ⟨(modPow x 0).comp base,Subsingleton.elim _ _,fun hn => (hn rfl).elim⟩
  have step (n : ℕ) (u : L n) : ∃ v : L (n+1), (reduce x n.le_succ).comp v.val = u.val := by
    by_cases hn : n = 0
    · subst n
      refine ⟨⟨(modPow x 1).comp base,?_,fun _ => rfl⟩,Subsingleton.elim _ _⟩
      apply AlgHom.ext
      intro a
      change Ideal.Quotient.mk _ (base (f a)) = Ideal.Quotient.mk _ (p a)
      rw [Ideal.Quotient.eq,pow_one,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact (DFunLike.congr_fun hp a).symm
    · have onto : Function.Surjective (reduce x n.le_succ) := by
        intro a
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨modPow x (n+1) a,rfl⟩
      obtain ⟨v,hv,hvf⟩ := ht.lift_small (small x surj hn) onto
        ((modPow x (n+1)).comp p) u.val (u.property.2 hn) (by rw [u.property.1]; rfl)
      refine ⟨⟨v,hvf,fun h => ?_⟩,hv⟩
      rw [← residue_reduce x n.le_succ hn h,AlgHom.comp_assoc,hv,u.property.2 hn]
  choose stepFn compat using step
  let g : ∀ n, L n := Nat.rec init stepFn
  have hc {m n : ℕ} (h : m ≤ n) : (reduce x h).comp (g n).val = (g m).val := by
    induction n,h using Nat.le_induction with
    | base =>
      apply AlgHom.ext
      intro a
      obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective ((g m).val a)
      rw [AlgHom.comp_apply,← hb]
      rfl
    | succ n h ih =>
      have hs : (reduce x n.le_succ).comp (g (n+1)).val = (g n).val := compat n (g n)
      simp only [reduce] at hs ih ⊢
      rw [← Ideal.Quotient.factorₐ_comp R
        (Ideal.pow_le_pow_right n.le_succ) (Ideal.pow_le_pow_right h),AlgHom.comp_assoc,hs,ih]
  let u := IsAdicComplete.liftAlgHom (𝔪) (fun n => (g n).val) hc
  have hu (n : ℕ) : (modPow x n).comp u = (g n).val :=
    IsAdicComplete.mkₐ_comp_liftAlgHom _ _ hc n
  refine ⟨u,?_,?_⟩
  · rw [← (g 1).property.2 one_ne_zero,← hu]
    rfl
  · apply IsAdicComplete.algHom_ext (𝔪)
    intro n
    rw [← AlgHom.comp_assoc,hu,(g n).property.1]

end CatLib.Affine.LiftsResidueTangents
