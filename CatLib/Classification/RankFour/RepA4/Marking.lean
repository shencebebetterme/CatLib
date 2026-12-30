/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:31:24 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Rotation
import CatLib.FusionCategory.Pointed.TrivialFormFiber

/-! # Recognition of the two marked planes

A fixed-point-free action by a group of order three rules out the cyclic
group of order four. In a suitable basis the action is triality. Its sole
nontrivial orbit has a common spin whose square is one by polarization.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private theorem no_free_cyclic (t : Cyclic 4 ≃* Cyclic 4) :
    ∃ a, a ≠ 1 ∧ t a = a := by
  obtain ⟨i,rfl⟩ := Shape.aut_complete (s := .cyclicFour) t
  exact (show ∀ j : Fin 2, ∃ a : Cyclic 4, a ≠ 1 ∧
    Shape.cyclicFour.aut j a = a by decide +kernel) i

private theorem align (t : Klein ≃* Klein) (free : ∀ a, a ≠ 1 → t a ≠ a) :
    ∃ u : Klein ≃* Klein, ∀ a, t (u a) = u (rotate (Cyclic.gen 3) a) := by
  obtain ⟨i,rfl⟩ := Shape.aut_complete (s := .kleinFour) t
  have change_basis : ∀ j : Fin 6, (∀ a : Klein, a ≠ 1 → Shape.kleinFour.aut j a ≠ a) →
      ∃ l : Fin 6, ∀ a : Klein,
        Shape.kleinFour.aut j (Shape.kleinFour.aut l a) =
          Shape.kleinFour.aut l (rotate (Cyclic.gen 3) a) := by decide +kernel
  obtain ⟨l,h⟩ := change_basis i free
  exact ⟨Shape.kleinFour.aut l,h⟩

variable {H : Type*} [CommGroup H] [Finite H] (ρ : Three →* MulAut H)

theorem marked_plane (card : Nat.card H = 4)
    (free : ∀ g a, a ≠ 1 → ρ g a = a → g = 1) :
    ∃ e : Klein ≃* H, ∀ g a, ρ g (e a) = e (rotate g a) := by
  let t := Cyclic.gen 3
  have nt : t ≠ 1 := by decide +kernel
  have avoid {A : Type} [CommGroup A] (f : H ≃* A) :
      ∀ a, a ≠ 1 → ((f.symm.trans (ρ t)).trans f) a ≠ a := by
    intro a ne fix
    have na : f.symm a ≠ 1 := fun eq => ne ((f.symm.map_eq_one_iff).mp eq)
    exact nt (free t _ na (f.injective (fix.trans (f.apply_symm_apply a).symm)))
  rcases (ModularData.nonempty_mulEquiv_of_card_le_five H).2.2.1 card with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · obtain ⟨a,ne,fix⟩ := no_free_cyclic ((f.symm.trans (ρ t)).trans f)
    exact (avoid f a ne fix).elim
  obtain ⟨u,hu⟩ := align _ (avoid f)
  let e := u.trans f.symm
  have step (a : Klein) : ρ t (e a) = e (rotate t a) :=
    f.injective ((hu a).trans (f.apply_symm_apply _).symm)
  have powers (n : ℕ) (a : Klein) : ρ (t ^ n) (e a) = e (rotate (t ^ n) a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,ih,step]
  refine ⟨e,fun g a => ?_⟩
  rw [← Cyclic.gen_pow_val g]
  exact powers _ a

theorem marked_form (Q : PreMetricForm ℂ H) (inv : ∀ g a, Q.q (ρ g a) = Q.q a)
    (e : Klein ≃* H) (he : ∀ g a, ρ g (e a) = e (rotate g a)) :
    ∃ b, ∀ a, Q.q (e a) = (cocycle b).val.2 a a := by
  let q := Q.q (e Klein.x)
  have common (a : Klein) (ne : a ≠ 1) : Q.q (e a) = q := by
    obtain ⟨g,rfl⟩ := rotate_orbit a ne
    rw [← he,inv]
  have p : polarization Q.q (e Klein.x) (e Klein.y) = q⁻¹ := by
    rw [polarization,← map_mul,common (Klein.x*Klein.y) (by decide +kernel),
      common Klein.y (by decide +kernel)]
    change q / (q*q) = q⁻¹
    simp [div_eq_mul_inv,← mul_assoc]
  have square : q ^ 2 = 1 := by
    have t := Q.polar_mul (e Klein.x) (e Klein.x) (e Klein.y)
    rw [← sq,← map_pow,Klein.square,map_one,p,← sq,inv_pow] at t
    simpa [polarization,Q.q_one] using t.symm
  have sign : ∃ b, q = BoolSign.sign b := by
    have sqc : (q : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val,square]; rfl
    rcases sq_eq_one_iff.mp sqc with d|d
    · exact ⟨false,Units.ext d⟩
    · exact ⟨true,Units.ext d⟩
  obtain ⟨b,hb⟩ := sign
  refine ⟨b,fun a => ?_⟩
  rw [diagonal]
  split
  · subst a; rw [map_one,Q.q_one]
  · exact (common a ‹_›).trans hb

end CatLib.RankFour.RepA4
