/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:25:04 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.Action

/-! # Marking the full action on a plane

A basis adapted to a fixed-point-free rotation can be rotated once
more to put the reflecting axis into the prescribed position.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
open RankFour.RepA4
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

theorem move_rotations (g : Three) : move (rotations g) = rotate g := by
  change rotate g * (if (1 : GeneralizedDihedral.Two) = 1 then 1 else reflection) = _
  rw [ite_eq_left rfl,mul_one]

private theorem align (t : MulAut Klein)
    (reverse : ∀ a, t (rotate (Cyclic.gen 3) a) = rotate (Cyclic.gen 3)⁻¹ (t a)) :
    ∃ g : Three, ∀ a, t (rotate g a) = rotate g (move mirror a) := by
  obtain ⟨i,rfl⟩ := Shape.aut_complete (s := .kleinFour) t
  have test : ∀ i : Fin 6,
      (∀ a : Klein, Shape.kleinFour.aut i (rotate (Cyclic.gen 3) a) =
        rotate (Cyclic.gen 3)⁻¹ (Shape.kleinFour.aut i a)) →
      ∃ g : Three, ∀ a : Klein,
        Shape.kleinFour.aut i (rotate g a) = rotate g (move mirror a) := by decide +kernel
  exact test i reverse

theorem decompose (g : Triangle) :
    ∃ u : Three, g = rotations u ∨ g = rotations u * mirror := by
  revert g
  decide +kernel

variable {H : Type*} [CommGroup H] [Finite H] (ρ : Triangle →* MulAut H) (Q : PreMetricForm ℂ H)

theorem marking (card : Nat.card H = 4)
    (free : ∀ g a, a ≠ 1 → ρ (rotations g) a = a → g = 1)
    (inv : ∀ g a, Q.q (ρ g a) = Q.q a) :
    ∃ (b : Bool) (e : Klein ≃* H), (∀ a, Q.q (e a) = (cocycle b).val.2 a a) ∧
      ∀ g a, ρ g (e a) = e ((symmetry b).onDegrees g a) := by
  let r := ρ.comp rotations
  obtain ⟨f,hf⟩ := marked_plane r card free
  let t := (f.trans (ρ mirror)).trans f.symm
  have flip (a : Klein) :
      t (rotate (Cyclic.gen 3) a) = rotate (Cyclic.gen 3)⁻¹ (t a) := by
    apply f.injective
    rw [← hf]
    change f (f.symm (ρ mirror (f (rotate (Cyclic.gen 3) a)))) =
      r (Cyclic.gen 3)⁻¹ (f (f.symm (ρ mirror (f a))))
    rw [f.apply_symm_apply,f.apply_symm_apply,← hf]
    change ρ mirror (ρ turn (f a)) = ρ (rotations (Cyclic.gen 3)⁻¹) (ρ mirror (f a))
    rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,
      show mirror * turn = rotations (Cyclic.gen 3)⁻¹ * mirror by decide +kernel]
  obtain ⟨v,hv⟩ := align t flip
  let e := (rotate v).trans f
  have rot (g : Three) (a : Klein) : r g (e a) = e (rotate g a) := by
    change r g (f (rotate v a)) = f (rotate v (rotate g a))
    rw [hf, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul,mul_comm g v]
  have refl (a : Klein) : ρ mirror (e a) = e (move mirror a) := by
    change ρ mirror (f (rotate v a)) = f (rotate v (move mirror a))
    rw [← hv]
    exact (f.apply_symm_apply _).symm
  obtain ⟨b,q⟩ := marked_form r Q (fun g => inv (rotations g)) e rot
  refine ⟨b,e,q,fun g a => ?_⟩
  change ρ g (e a) = e (move g a)
  obtain ⟨u,rfl|rfl⟩ := decompose g
  · rw [move_rotations]
    exact rot u a
  · rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, refl, move_rotations]
    exact rot u _

end CatLib.RankFive.RepS4
