/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:55:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeckTransport
public import CatLib.FusionCategory.Frobenius.ChartAutomorphism

/-! # The Frobenius action on the bounded geometric group

Pullback by prime-field Frobenius induces an automorphism whose inverse
has the required e-th power. It suffices that pullback preserve the
open and the subgroup on which the power relations are imposed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open NormalExtension
namespace OpenChart
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
  {D : MvPolynomial J k} {C : Constants P k} {X : OpenChart C D}
  {H : Subgroup P.G} {r : ℕ}
variable {t e : ℕ} [Fact t.Prime] [CharP k t]
    (T : PrimeAction C t) (nz : D ≠ 0) (fixed : coefficients J k t D = D)
    (labels : ∀ g ∈ H, T.shift g ∈ H) (size : Nat.card k = t^e) (he : 0 < e)

include nz fixed labels size he in
theorem action_of_shift [H.Normal] (X : OpenChart C D) (r : ℕ)
    (u : X.A →* X.A) (c : Continuous u) (eq : ∀ g, u (X.π g) = X.π (T.shift g)) :
    ∃ φ : X.quotient H r ≃ₜ* X.quotient H r,
      Nonempty (X.Action H r (frobeniusPower φ e)) := by
  have same (x : X.A) : X.d (u x) = X.d x := by
    obtain ⟨g,rfl⟩ := X.onto x
    rw [eq,X.degree,X.degree,T.shift_degree]
  let f : X.B →* X.B := (u.comp X.i).codRestrict X.d.ker fun x =>
    (same _).trans (show X.d (X.i x) = 1 from (show X.d.ker from x).property)
  have comm (x) : X.i (f x) = u (X.i x) := rfl
  have cf : Continuous f := continuous_induced_rng.mpr (c.comp X.inclusion.continuous)
  obtain ⟨a,d,act⟩ := T.deck size
  refine action_of_iterate r he (X.π a) ((X.degree _).trans d) f cf ?_ ?_
  · rintro x ⟨g,m,h,q⟩
    exact ⟨_,T.shift_curve fixed g m,labels g h,by rw [comm,← q,eq]⟩
  intro x
  have a1 : Function.Semiconj X.i f u := comm
  have a2 : Function.Semiconj X.π T.shift u := fun g => (eq g).symm
  rw [a1.iterate_right e x]
  obtain ⟨g,hg⟩ := X.onto (X.i x)
  rw [← hg,← a2.iterate_right e g,T.iterate_conjugate X.unramified nz act]

include nz fixed labels size he in
theorem full_action [H.Normal] (r : ℕ) :
    ∃ φ : (full C D).quotient H r ≃ₜ* (full C D).quotient H r,
      Nonempty ((full C D).Action H r (frobeniusPower φ e)) := by
  obtain ⟨u,c,eq⟩ := T.on_fundamental nz fixed
  exact action_of_shift T nz fixed labels size he (full C D) r u c eq

end OpenChart
end CatLib.Frobenius.External.Companion.Affine
