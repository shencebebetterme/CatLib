/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:16:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameArithmetic

/-! # The coefficient Frobenius on the tame group
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.OpenChart
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open NormalExtension
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
    {D : MvPolynomial J k} {C : Constants P k} {p m e : ℕ}

variable {X : OpenChart C D}

theorem tame_induce (p : ℕ) (f : X.B →* X.B) (c : Continuous f)
    (pres : ∀ x ∈ X.loops ⊤, f x ∈ X.loops ⊤) :
    ∃ h : X.tameGroup p →* X.tameGroup p, Continuous h ∧
      ∀ x, h (X.tameMap p x) = X.tameMap p (f x) :=
  factor_tame (X := X) (f := (X.tameMap p).comp f) ((X.tame_continuous p).comp c)
    (fun x m u => tame_kill (pres x m) (u.map f c))

theorem tame_inner (X : OpenChart C D) (p : ℕ) (a : X.A) :
    ∃ h : X.tameGroup p →* X.tameGroup p,
      ∀ x, h (X.tameMap p x) = X.tameMap p (X.inclusion.action a x) := by
  have c : Continuous (X.inclusion.action a) := by
    rw [(X.inclusion.continuous.isClosedEmbedding X.inclusion.injective).isInducing.continuous_iff]
    simp only [Function.comp_def,X.inclusion.conjugate]
    exact (continuous_const.mul X.inclusion.continuous).mul continuous_const
  obtain ⟨h,_,eq⟩ := tame_induce p (X := X) (X.inclusion.action a).toMonoidHom c (by
    rintro x ⟨b,m,_,e⟩
    obtain ⟨g,rfl⟩ := X.onto a
    exact ⟨_,curve_conj m g,Subgroup.mem_top _,by
      change X.π (g*b*g⁻¹) = X.i (X.inclusion.action (X.π g) x)
      rw [X.inclusion.conjugate,map_mul,map_mul,map_inv,e]⟩)
  exact ⟨h,eq⟩

theorem tame_iterate (p : ℕ) (he : 0 < e) (a : X.A) (deg : X.d a = frobenius)
    (f : X.B →* X.B) (c : Continuous f) (pres : ∀ x ∈ X.loops ⊤, f x ∈ X.loops ⊤)
    (act : ∀ x : X.B, X.i (f^[e] x) = a⁻¹ * X.i x * a) :
    ∃ φ : X.tameGroup p ≃ₜ* X.tameGroup p,
      (∀ x, φ.symm (X.tameMap p x) = X.tameMap p (f x)) ∧
      Nonempty (X.TameAction p (frobeniusPower φ e)) := by
  obtain ⟨h,ch,eq⟩ := tame_induce p f c pres
  obtain ⟨j,ej⟩ := X.tame_inner p a
  have iter (x) : h^[e] (X.tameMap p x) = X.tameMap p (f^[e] x) :=
    ((show Function.Semiconj (X.tameMap p) f h from fun y => (eq y).symm).iterate_right e x).symm
  have l : Function.LeftInverse j (h^[e]) := by
    intro z
    obtain ⟨x,rfl⟩ := X.tame_onto p z
    rw [iter,ej]
    apply congrArg (X.tameMap p)
    apply X.inclusion.injective
    rw [X.inclusion.conjugate,act]
    group
  have u : Function.RightInverse j (h^[e]) := by
    intro z
    obtain ⟨x,rfl⟩ := X.tame_onto p z
    rw [ej,iter]
    apply congrArg (X.tameMap p)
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
  let ψ : X.tameGroup p ≃ₜ* X.tameGroup p := ⟨v,ch,w.continuous_symm⟩
  refine ⟨ψ.symm,fun x => eq x,⟨⟨a,deg,fun x y hy => ?_⟩⟩⟩
  apply l.injective
  rw [iter,frobeniusPower_apply]
  have left : Function.LeftInverse h ψ.symm := ψ.apply_symm_apply
  rw [left.iterate e (X.tameMap p x)]
  apply congrArg (X.tameMap p)
  apply X.inclusion.injective
  rw [act,hy]
  group



variable [Fact p.Prime] [CharP k p] (T : PrimeAction C p)

def Pulls (X : OpenChart C D) (φ : X.tameGroup p ≃ₜ* X.tameGroup p) : Prop :=
  ∀ (g : P.G) (x y : X.B), X.i x = X.π g → X.i y = X.π (T.shift g) →
    φ.symm (X.tameMap p x) = X.tameMap p y

theorem tame_shift (nz : D ≠ 0) (fixed : coefficients J k p D = D)
    (size : Nat.card k = p^e) (he : 0 < e) (X : OpenChart C D)
    (u : X.A →* X.A) (c : Continuous u) (eq : ∀ g, u (X.π g) = X.π (T.shift g)) :
    ∃ φ : X.tameGroup p ≃ₜ* X.tameGroup p,
      Pulls T X φ ∧ Nonempty (X.TameAction p (frobeniusPower φ e)) := by
  have same (x : X.A) : X.d (u x) = X.d x := by
    obtain ⟨g,rfl⟩ := X.onto x
    rw [eq,X.degree,X.degree,T.shift_degree]
  let f : X.B →* X.B := (u.comp X.i).codRestrict X.d.ker fun x =>
    (same _).trans (show X.d (X.i x) = 1 from (show X.d.ker from x).property)
  have comm (x) : X.i (f x) = u (X.i x) := rfl
  have cf : Continuous f := continuous_induced_rng.mpr (c.comp X.inclusion.continuous)
  obtain ⟨a,d,act⟩ := T.deck size
  obtain ⟨φ,eqφ,w⟩ := tame_iterate p (X := X) he (X.π a) ((X.degree _).trans d) f cf (by
    rintro x ⟨g,m,_,q⟩
    exact ⟨_,T.shift_curve fixed g m,Subgroup.mem_top _,by rw [comm,← q,eq]⟩) (by
    intro x
    have a1 : Function.Semiconj X.i f u := comm
    have a2 : Function.Semiconj X.π T.shift u := fun g => (eq g).symm
    rw [a1.iterate_right e x]
    obtain ⟨g,hg⟩ := X.onto (X.i x)
    rw [← hg,← a2.iterate_right e g,T.iterate_conjugate X.unramified nz act])
  · refine ⟨φ,?_,w⟩
    intro g x y hx hy
    rw [eqφ]
    apply congrArg (X.tameMap p)
    apply X.inclusion.injective
    rw [comm,hx,eq,hy]


theorem tame_full (nz : D ≠ 0) (fixed : coefficients J k p D = D)
    (size : Nat.card k = p^e) (he : 0 < e) :
    ∃ φ : (full C D).tameGroup p ≃ₜ* (full C D).tameGroup p,
      Pulls T (full C D) φ ∧ Nonempty ((full C D).TameAction p (frobeniusPower φ e)) := by
  obtain ⟨u,c,eq⟩ := T.on_fundamental nz fixed
  exact tame_shift T nz fixed size he (full C D) u c eq

end CatLib.Frobenius.External.Companion.Affine.OpenChart
