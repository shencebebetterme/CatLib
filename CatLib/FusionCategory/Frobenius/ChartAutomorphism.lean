/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:53:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartAction

/-! # Recovering prime Frobenius from pullback on a finite extension

The pullback acts contravariantly. If its e-th iterate on geometric
loops is inverse conjugation by an arithmetic Frobenius lift, then it
induces an automorphism on the power quotient. Its inverse is the
action whose e-th power we need for the arithmetic construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open NormalExtension
namespace OpenChart
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
  {D : MvPolynomial J k} {C : Constants P k} {X : OpenChart C D}
  {H : Subgroup P.G} {r : ℕ}

variable (X H r)

theorem factor_loops (f : X.B →* X.B) (c : Continuous f)
    (pres : ∀ x ∈ X.loops H, f x ∈ X.loops H) :
    ∃ h : X.quotient H r →* X.quotient H r,
      Continuous h ∧ ∀ x, h (X.s H r x) = X.s H r (f x) := by
  let j := (X.s H r).comp f
  have cj : Continuous j := (X.continuous_s H r).comp c
  have sub : X.relations H r ≤ j.ker := by
    apply Subgroup.topologicalClosure_minimal _ _ (isClosed_singleton.preimage cj :
      IsClosed (j ⁻¹' {1}))
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,m,rfl⟩
    change X.s H r (f _) = 1
    rw [map_pow]
    exact X.kills H r _ (pres x m)
  refine ⟨QuotientGroup.lift _ j sub,?_,fun _ => rfl⟩
  have u := X.continuous_s H r
  exact (u.isClosedMap.isQuotientMap u (X.onto_s H r)).continuous_iff.mpr cj

theorem inner [hn : H.Normal] (a : X.A) :
    ∃ h : X.quotient H r →* X.quotient H r,
      ∀ x, h (X.s H r x) = X.s H r (X.inclusion.action a x) := by
  have c : Continuous (X.inclusion.action a) := by
    rw [(X.inclusion.continuous.isClosedEmbedding X.inclusion.injective).isInducing.continuous_iff]
    simp only [Function.comp_def,X.inclusion.conjugate]
    exact (continuous_const.mul X.inclusion.continuous).mul continuous_const
  obtain ⟨h,_,eq⟩ := X.factor_loops H r (X.inclusion.action a).toMonoidHom c (by
    rintro x ⟨b,m,k,e⟩
    obtain ⟨g,rfl⟩ := X.onto a
    exact ⟨_,curve_conj m g,hn.conj_mem b k g,by
      change X.π (g*b*g⁻¹) = X.i (X.inclusion.action (X.π g) x)
      rw [X.inclusion.conjugate,map_mul,map_mul,map_inv,e]⟩)
  exact ⟨h,eq⟩

variable {X H} {e : ℕ}

theorem action_of_iterate [H.Normal] (he : 0 < e) (a : X.A) (deg : X.d a = frobenius)
    (f : X.B →* X.B) (c : Continuous f) (pres : ∀ x ∈ X.loops H, f x ∈ X.loops H)
    (act : ∀ x : X.B, X.i (f^[e] x) = a⁻¹ * X.i x * a) :
    ∃ φ : X.quotient H r ≃ₜ* X.quotient H r,
      Nonempty (X.Action H r (frobeniusPower φ e)) := by
  obtain ⟨h,ch,eq⟩ := X.factor_loops H r f c pres
  obtain ⟨j,ej⟩ := X.inner H r a
  have iter (x) : h^[e] (X.s H r x) = X.s H r (f^[e] x) :=
    ((show Function.Semiconj (X.s H r) f h from fun y => (eq y).symm).iterate_right e x).symm
  have l : Function.LeftInverse j (h^[e]) := by
    intro z
    obtain ⟨x,rfl⟩ := X.onto_s H r z
    rw [iter,ej]
    apply congrArg (X.s H r)
    apply X.inclusion.injective
    rw [X.inclusion.conjugate,act]
    group
  have u : Function.RightInverse j (h^[e]) := by
    intro z
    obtain ⟨x,rfl⟩ := X.onto_s H r z
    rw [ej,iter]
    apply congrArg (X.s H r)
    apply X.inclusion.injective
    rw [act,X.inclusion.conjugate]
    group
  have bij : Function.Bijective h := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    constructor
    · intro x y heq
      apply l.injective
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply h n y,heq]
    intro z
    exact ⟨h^[n] (j z),(Function.iterate_succ_apply' h n _).symm.trans (u z)⟩
  let v := MulEquiv.ofBijective h bij
  let w := v.toEquiv.toHomeomorphOfContinuousClosed ch ch.isClosedMap
  let ψ : X.quotient H r ≃ₜ* X.quotient H r := ⟨v,ch,w.continuous_symm⟩
  refine ⟨ψ.symm,⟨⟨a,deg,fun x y hy => ?_⟩⟩⟩
  apply l.injective
  rw [iter,frobeniusPower_apply]
  have left : Function.LeftInverse h ψ.symm := ψ.apply_symm_apply
  rw [left.iterate e (X.s H r x)]
  apply congrArg (X.s H r)
  apply X.inclusion.injective
  rw [act,hy]
  group

end OpenChart
end CatLib.Frobenius.External.Companion.Affine
