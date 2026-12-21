/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:40:58 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Root

/-! # Naturality of positive square roots across different objects -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

variable {p : X ⟶ X} {q : Y ⟶ Y}

theorem Positive.cancel_right (Q : Positive q) {e : X ⟶ Y}
    (h : e ≫ q ≫ dagger e = 0) : e ≫ q = 0 := by
  obtain ⟨a,rfl⟩ := Q
  have w : (e ≫ a) ≫ dagger (e ≫ a) = 0 := by simpa using h
  rw [← Category.assoc,(comp_dagger_eq_zero_iff _).mp w,Limits.zero_comp]

/-- The homogeneous Sylvester equation for two positive operators. -/
theorem Positive.sylvester (P : Positive p) (Q : Positive q) {e : X ⟶ Y}
    (h : p ≫ e + e ≫ q = 0) : p ≫ e = 0 ∧ e ≫ q = 0 := by
  have a : p ≫ (e ≫ dagger e) + e ≫ q ≫ dagger e = 0 := by
    simpa only [Preadditive.add_comp,Category.assoc,Limits.zero_comp]
      using congrArg (· ≫ dagger e) h
  have b := congrArg dagger a
  simp only [dagger_add,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,
    P.adjoint,Q.adjoint,dagger_zero] at b
  rw [Category.assoc e q] at b
  have c : p ≫ (e ≫ dagger e) = (e ≫ dagger e) ≫ p := add_right_cancel (a.trans b.symm)
  have m := Q.cancel_right ((P.mul (positive_square e) c).zero (Q.sandwich e) a).2
  exact ⟨by simpa only [m,add_zero] using h,m⟩

theorem Positive.intertwine (P : Positive p) (Q : Positive q) (f : X ⟶ Y)
    (h : (p ≫ p) ≫ f = f ≫ q ≫ q) : p ≫ f = f ≫ q := by
  let e := p ≫ f - f ≫ q
  obtain ⟨u,v⟩ := P.sylvester Q (e := e) (by
    simp only [e,Preadditive.comp_sub,Preadditive.sub_comp,← Category.assoc,h]
    abel)
  have m : e ≫ dagger e ≫ e = 0 := by
    have t : dagger e = dagger f ≫ p - q ≫ dagger f := by
      apply add_right_cancel (b := q ≫ dagger f)
      rw [sub_add_cancel,← show dagger (f ≫ q) = q ≫ dagger f by rw [DaggerCategory.dagger_comp,Q.adjoint],
        ← dagger_add,show e + f ≫ q = p ≫ f from sub_add_cancel _ _,DaggerCategory.dagger_comp,P.adjoint]
    rw [t,Preadditive.sub_comp (dagger f ≫ p) (q ≫ dagger f) e,
      Preadditive.comp_sub e,Category.assoc (dagger f) p,u,Category.assoc q (dagger f),
      ← Category.assoc e q,v]
    simp
  have z : (e ≫ dagger e) ≫ dagger (e ≫ dagger e) = 0 := by
    rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,Category.assoc,
      ← Category.assoc (dagger e),← Category.assoc,m,Limits.zero_comp]
  exact sub_eq_zero.mp ((comp_dagger_eq_zero_iff _).mp ((comp_dagger_eq_zero_iff _).mp z))

theorem root_natural (P : Positive p) (Q : Positive q) (f : X ⟶ Y) (h : p ≫ f = f ≫ q) :
    root P ≫ f = f ≫ root Q :=
  (root_positive P).intertwine (root_positive Q) f (by rw [root_square,root_square,h])

theorem Positive.unique {r : X ⟶ X} (P : Positive p) (R : Positive r)
    (e : p ≫ p = r ≫ r) : p = r := by
  simpa using P.intertwine R (𝟙 X) (by simpa using e)

end CatLib.CStarCategory
