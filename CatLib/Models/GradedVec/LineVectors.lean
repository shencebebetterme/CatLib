/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:54:08 +08:00
-/
module

public import CatLib.Models.GradedVec.Line

/-! # Homogeneous elements as maps from lines

A vector x of degree a determines the unique graded map k_a → X sending
the canonical basis vector in k_a to x.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory
universe u
variable {k G : Type u} [Field k]

/-- The canonical element 1 of the line k_a. -/
def lineVector (a : G) : (line k a).obj.obj ⟨a⟩ := (lineSelf k a).inv (1 : k)

/-- The graded map k_a → X associated to a homogeneous vector x_a. -/
def fromLine {X : GradedVec k G} {a : G} (x : X.obj.obj ⟨a⟩) : line k a ⟶ X := by
  classical
  apply ObjectProperty.homMk
  exact Discrete.natTrans fun ⟨g⟩ => if h : g = a then by
    subst g
    exact (lineSelf k a).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
    else 0

@[simp] theorem fromLine_vector {X : GradedVec k G} {a : G} (x : X.obj.obj ⟨a⟩) :
    (fromLine x).hom.app ⟨a⟩ (lineVector a) = x := by
  classical
  simp [fromLine, lineVector, Discrete.natTrans]

/-- Evaluation on the basis vector gives Hom(k_a,X) ≃ X_a. -/
def fromLineEquiv (X : GradedVec k G) (a : G) : (line k a ⟶ X) ≃ X.obj.obj ⟨a⟩ where
  toFun f := f.hom.app ⟨a⟩ (lineVector a)
  invFun := fromLine
  right_inv := fromLine_vector
  left_inv f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    ext y
    by_cases eq : g = a
    · subst g
      obtain ⟨t, rfl⟩ := (lineSelf k a).toLinearEquiv.symm.surjective y
      change (fromLine (f.hom.app ⟨a⟩ (lineVector a))).hom.app ⟨a⟩ ((lineSelf k a).inv t) = f.hom.app ⟨a⟩ ((lineSelf k a).inv t)
      have h : (lineSelf k a).inv t = t • lineVector (k := k) a := by simp [lineVector, ← map_smul]
      rw [h, map_smul, map_smul, fromLine_vector]
    · have z := @Subsingleton.elim _ (line_off k (Ne.symm eq)) y 0
      simp [z]

/-- Evaluation at 1 is k-linear, giving Hom(k_a,X) ≃ₗ[k] X_a. -/
def fromLineLinearEquiv (X : GradedVec k G) (a : G) : (line k a ⟶ X) ≃ₗ[k] X.obj.obj ⟨a⟩ :=
  { fromLineEquiv X a with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

end CatLib.GradedVec
