/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:19:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalClasses

/-! # Test a single local coboundary by reduction of a linear functional
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
open IsUltrametricDist

variable {B J V : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [AddCommGroup V] [Module ℂ V] {D : Set B} {x : J → B}
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}
variable [FiniteDimensional ℂ V] {t : B} {f : Dual ℂ V}
local notation "vκ" => vectorPlace V κ

theorem FreeAt.small_character (h : FreeAt ℓ D x) (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) (R : Reduction κ)
    (u : IntegralDefect κ α f) {y : adicCocycles κ.toRingHom α}
    (m : y ∈ vanishing κ.toRingHom α D)
    (ys : ∀ i, ‖vκ (eval (x i) y)‖ < 1) (fs : ∀ i, ‖κ (f (eval (x i) y))‖ ≤ 1) :
    ∃ d : ModCharacter ℓ D, ∀ g, d.val g = R.val (f (eval g y)) := by
  have a : Continuous fun g => vκ (eval g y) := by
    rw [continuous_vectorPlace]
    exact adicCocycles.continuous y
  have bound (g : B) : ‖vκ (eval g y)‖ < 1 := by
    refine h.mul_induction (C := fun g => ‖vκ (eval g y)‖ < 1) ?_ ?_ ?_ ?_ ys g
    · simpa only [Metric.ball,dist_zero_right,preimage_ofPred_eq] using
        (isClosed_ball 0 1).preimage a
    · simp [eval_one]
    · intro b g l r
      have step := (small b).move r.le
      rw [law,← sub_add_cancel (α b (eval g y)) (eval g y),map_add,map_add]
      exact (norm_add_le_max _ _).trans_lt
        (max_lt ((norm_add_le_max _ _).trans_lt (max_lt step r)) l)
    intro b hb w
    rw [relations_vanish triv m b hb w]
    simp
  have c : Continuous fun g => κ (f (eval g y)) := y.property f
  have e (g b : B) : f (eval (g*b) y) =
      f (eval g y) + f (eval b y) + defect α f g (eval b y) := by
    rw [law,defect_apply,map_add]
    abel
  have integral (g : B) : ‖κ (f (eval g y))‖ ≤ 1 := by
    refine h.mul_induction (C := fun g => ‖κ (f (eval g y))‖ ≤ 1)
      (isClosed_le c.norm continuous_const) ?_ ?_ ?_ fs g
    · simp [eval_one]
    · intro b g l r
      rw [e,map_add,map_add]
      exact (norm_add_le_max _ _).trans
        (max_le ((norm_add_le_max _ _).trans (max_le l r)) (u.bound b (bound g).le))
    intro b hb w
    rw [relations_vanish triv m b hb w]
    simp
  refine ⟨⟨_,R.lc c integral,?_,?_⟩,fun g => rfl⟩
  · intro g b
    rw [e,R.add _ (u.bound _ (bound _).le),R.add (integral g) (integral b),
      R.small (u.small g (bound b)),add_zero]
    rw [map_add]
    exact (norm_add_le_max _ _).trans (max_le (integral g) (integral b))
  intro g mg
  rw [m _ mg,map_zero,R.zero]

end CatLib.Frobenius.External.Companion
