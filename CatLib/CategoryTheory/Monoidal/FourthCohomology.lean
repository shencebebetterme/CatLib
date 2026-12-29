/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:39:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Nerve
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

/-! # Fourth cohomology of a monoidal nerve

Use multiplicative coefficients with trivial action. All triangles and
tetrahedra are retained, including degenerate simplices. The differential
in degrees three and four is the alternating product over the faces.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalSimplex

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [MonoidalCategory M] {A : Type*} [CommGroup A]

/-- A scalar function on the four-simplices with the six-face equation. -/
def IsCocycle₄ (c : MonoidalSimplex M 4 → A) : Prop :=
  ∀ x : MonoidalSimplex M 5,
    c (x.face 0) * c (x.face 2) * c (x.face 4) =
    c (x.face 1) * c (x.face 3) * c (x.face 5)

/-- The alternating product over the tetrahedra of a four-simplex. -/
def coboundary₃ (u : MonoidalSimplex M 3 → A) (x : MonoidalSimplex M 4) : A :=
  (u (x.face 0) * u (x.face 2) * u (x.face 4)) / (u (x.face 1) * u (x.face 3))

theorem isCocycle₄_coboundary₃ (u : MonoidalSimplex M 3 → A) :
    IsCocycle₄ (coboundary₃ u) := by
  intro x
  simp only [coboundary₃,div_mul_div_comm,
    x.face_face 0 1 0 0 (by decide),
    x.face_face 0 2 1 0 (by decide),
    x.face_face 0 3 2 0 (by decide),
    x.face_face 0 4 3 0 (by decide),
    x.face_face 0 5 4 0 (by decide),
    x.face_face 1 2 1 1 (by decide),
    x.face_face 1 3 2 1 (by decide),
    x.face_face 1 4 3 1 (by decide),
    x.face_face 1 5 4 1 (by decide),
    x.face_face 2 3 2 2 (by decide),
    x.face_face 2 4 3 2 (by decide),
    x.face_face 2 5 4 2 (by decide),
    x.face_face 3 4 3 3 (by decide),
    x.face_face 3 5 4 3 (by decide),
    x.face_face 4 5 4 4 (by decide)]
  rw [div_eq_div_iff_mul_eq_mul]
  generalize u ((x.face 1).face 0) = a01
  generalize u ((x.face 2).face 0) = a02
  generalize u ((x.face 3).face 0) = a03
  generalize u ((x.face 4).face 0) = a04
  generalize u ((x.face 5).face 0) = a05
  generalize u ((x.face 2).face 1) = a12
  generalize u ((x.face 3).face 1) = a13
  generalize u ((x.face 4).face 1) = a14
  generalize u ((x.face 5).face 1) = a15
  generalize u ((x.face 3).face 2) = a23
  generalize u ((x.face 4).face 2) = a24
  generalize u ((x.face 5).face 2) = a25
  generalize u ((x.face 4).face 3) = a34
  generalize u ((x.face 5).face 3) = a35
  generalize u ((x.face 5).face 4) = a45
  ac_rfl

variable (M A)

/-- The group of scalar four-cocycles on the nerve. -/
def cocycles₄ : Subgroup (MonoidalSimplex M 4 → A) where
  carrier := {c | IsCocycle₄ c}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro c d hc hd x
    simp only [Pi.mul_apply]
    calc
      _ = (c (x.face 0) * c (x.face 2) * c (x.face 4)) *
          (d (x.face 0) * d (x.face 2) * d (x.face 4)) := by ac_rfl
      _ = _ := by rw [hc x,hd x]; ac_rfl
  inv_mem' := by
    intro c hc x
    simpa only [Pi.inv_apply,mul_inv] using congrArg Inv.inv (hc x)

/-- The degree-three differential with codomain the cycles. -/
def differential₃ : (MonoidalSimplex M 3 → A) →* cocycles₄ M A where
  toFun u := ⟨_,isCocycle₄_coboundary₃ u⟩
  map_one' := by ext x; simp [coboundary₃]
  map_mul' u v := by
    ext x
    change coboundary₃ (u*v) x = coboundary₃ u x * coboundary₃ v x
    simp only [coboundary₃,Pi.mul_apply,div_mul_div_comm]
    congr 1 <;> ac_rfl

/-- Fourth cohomology of the monoidal nerve with trivial coefficients. -/
abbrev FourthCohomology := cocycles₄ M A ⧸ (differential₃ M A).range

variable {M A} {c d : MonoidalSimplex M 4 → A}

/-- The cohomology class of a four-cocycle. -/
def IsCocycle₄.cls (h : IsCocycle₄ c) : FourthCohomology M A := QuotientGroup.mk (⟨c,h⟩ : cocycles₄ M A)

theorem IsCocycle₄.inv (hc : IsCocycle₄ c) : IsCocycle₄ c⁻¹ :=
  (cocycles₄ M A).inv_mem hc

theorem IsCocycle₄.inv_cls (hc : IsCocycle₄ c) : hc.inv.cls = hc.cls⁻¹ := rfl

theorem IsCocycle₄.cls_eq_iff (hc : IsCocycle₄ c) (hd : IsCocycle₄ d) :
    hc.cls = hd.cls ↔ ∃ u, ∀ x, c x = d x * coboundary₃ u x := by
  rw [cls,cls,QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨u,e⟩
    refine ⟨u,fun x => ?_⟩
    have w : coboundary₃ u x = c x / d x := congrFun (congrArg Subtype.val e) x
    rw [w,mul_div_cancel]
  · rintro ⟨u,e⟩
    refine ⟨u,Subtype.ext (funext fun x => ?_)⟩
    change coboundary₃ u x = c x / d x
    rw [e x,mul_div_cancel_left]

end CatLib.MonoidalSimplex
