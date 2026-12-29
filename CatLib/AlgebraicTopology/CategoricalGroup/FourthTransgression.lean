/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:26:17 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.NerveSection
public import CatLib.AlgebraicTopology.CategoricalGroup.LiftedSimplex

/-! # Transgression on coherent lifted simplices
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup.NerveFrame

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

namespace Lift
variable {D}

/-- Scalar multiplication on the unique strict comparison of a
three-simplex. The frame does not change. -/
def scale (y : P.Lift D 3) (z : A) : P.Lift D 3 := ⟨y.1,y.2.val.scale z,y.2.property⟩

/-- The alternating product of the five faces of an actual lifted
four-simplex. -/
def boundary (u : P.Lift D 3 → A) (y : P.Lift D 4) : A :=
  (u (y.face 0) * u (y.face 2) * u (y.face 4)) / (u (y.face 1) * u (y.face 3))

end Lift

/-- A cochain on lifted tetrahedra transgressing to a base cocycle and
increasing by the scalar action on the third homotopy group. -/
def IsFourthKInvariant (P : NerveFrame M S) (κ : FourthCohomology M A) : Prop :=
  ∃ (ω : MonoidalSimplex M 4 → A) (h : IsCocycle₄ ω) (u : P.Lift D 3 → A),
    h.cls = κ ∧ (∀ y, Lift.boundary u y = ω y.1) ∧ ∀ y z, u (y.scale z) = z * u y

namespace Section
variable (s : P.Section)

/-- Coordinate relative to the chosen section of the three-skeleton. -/
def coordinate (y : P.Lift D 3) : A :=
  (PreSimplex.exists_eq_rescale
    (x := s.pre y.1) (y := y.2.val.toPre) y.2.property.symm).choose 0 1 2 3

theorem coordinate_eq (y : P.Lift D 3) {β : Fin 4 → Fin 4 → Fin 4 → Fin 4 → A}
    (h : y.2.val.toPre = (s.pre y.1).rescale β) : s.coordinate D y = β 0 1 2 3 :=
  PreSimplex.rescale_apply _
    ((PreSimplex.exists_eq_rescale (x := s.pre y.1) (y := y.2.val.toPre)
      y.2.property.symm).choose_spec.symm.trans h) (i := 0) (j := 1) (l := 2) (m := 3)
      (by decide) (by decide) (by decide)

theorem coordinate_scale (y : P.Lift D 3) (z : A) :
    s.coordinate D (y.scale z) = z * s.coordinate D y := by
  obtain ⟨β,h⟩ := PreSimplex.exists_eq_rescale (x := s.pre y.1) (y := y.2.val.toPre)
    y.2.property.symm
  have e : (y.scale z).2.val.toPre =
      (s.pre y.1).rescale (fun i j l m => Pentagon.topChange z i j l m * β i j l m) := by
    change y.2.val.toPre.rescale (Pentagon.topChange z) = _
    rw [h,PreSimplex.rescale_comp]
  rw [s.coordinate_eq D y h,s.coordinate_eq D (y.scale z) e]
  simp [Pentagon.topChange]

theorem coordinate_face (y : P.Lift D 4) {β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A}
    (h : y.2.val.toPre = (s.pre y.1).rescale β) (i : Fin 5) :
    s.coordinate D (y.face i) =
      β (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3) := by
  apply s.coordinate_eq D (y.face i)
    (β := fun a b c d => β (i.succAbove a) (i.succAbove b) (i.succAbove c) (i.succAbove d))
  exact congrArg (·.pullback i.succAboveOrderEmb.toOrderHom) h

/-- The pentagon on the lifted simplex determines the coboundary. -/
theorem coordinate_boundary (y : P.Lift D 4) :
    Lift.boundary (s.coordinate D) y = s.phase D y.1 := by
  obtain ⟨β,h⟩ := PreSimplex.exists_eq_rescale (x := s.pre y.1) (y := y.2.val.toPre)
    y.2.property.symm
  have e := y.2.val.pentagon (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2)
    (by decide : (2 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4)
  change D.defect y.2.val.toPre 0 1 2 3 4 = 1 at e
  erw [h,D.rescale _ _ (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2)
    (by decide : (2 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4)] at e
  simp only [Lift.boundary,s.coordinate_face D y h]
  rw [mul_eq_one_iff_eq_inv,inv_div] at e
  exact e.symm

theorem isFourthKInvariant : P.IsFourthKInvariant D (s.κ₄ D) :=
  ⟨s.phase D,s.isCocycle D,s.coordinate D,rfl,s.coordinate_boundary D,s.coordinate_scale D⟩

end Section

end CatLib.CategoricalGroup.NerveFrame
