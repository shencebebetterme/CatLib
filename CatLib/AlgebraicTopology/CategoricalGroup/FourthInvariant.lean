/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:26:55 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.FourthTransgression

/-! # Uniqueness of the fourth invariant by transgression
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup.NerveFrame.Section

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w b c
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : Type w} [CommGroup A]
    {S : Products.{v,u,w,b,c} C A}

open MonoidalSimplex
variable {M : Type*} [Category* M] [MonoidalCategory M]
    {n : ℕ} (D : Pentagon S)

variable {P : NerveFrame M S}

variable (s : P.Section)

/-- Normalize the degenerate comparisons chosen by a section. -/
def liftThree (x : MonoidalSimplex M 3) : P.Lift D 3 := ⟨x,D.prepareThree (s.pre x),rfl⟩

/-- Fill the four-simplex by changing only the last strict comparison. -/
def liftFour (x : MonoidalSimplex M 4) : P.Lift D 4 := ⟨x,D.fillFour (s.pre x),rfl⟩

theorem liftFour_face (x : MonoidalSimplex M 4) (i : Fin 5) :
    (s.liftFour D x).face i =
      (s.liftThree D (x.face i)).scale (if i = 4 then s.phase D x else 1) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Subtype.ext
  exact D.fillFour_face (s.pre x) i

/-- The scalar action and the transgression equation on coherent
simplices alone determine the class on the base. -/
theorem isFourthKInvariant_iff (κ : FourthCohomology M A) :
    P.IsFourthKInvariant D κ ↔ κ = s.κ₄ D := by
  constructor
  · rintro ⟨ω,h,u,rfl,b,t⟩
    apply (h.cls_eq_iff (s.isCocycle D)).mpr
    refine ⟨fun x => u (s.liftThree D x),fun x => ?_⟩
    have e : Lift.boundary u (s.liftFour D x) = ω x := b _
    rw [← e]
    simp only [Lift.boundary,s.liftFour_face,t,coboundary₃]
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · rintro rfl
    exact s.isFourthKInvariant D

/-- All sections give the same cohomology class. -/
theorem κ₄_eq (t : P.Section) : s.κ₄ D = t.κ₄ D :=
  (t.isFourthKInvariant_iff D _).mp (s.isFourthKInvariant D)

end CatLib.CategoricalGroup.NerveFrame.Section
