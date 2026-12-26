/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The matrices of a half-braiding of Vec_G^ω at the one-dimensional objects.
-/
public import Canon.Lemmas.TensorCat.VecG.HalfBraidingMatrix
public import Canon.TensorCat.Functor
public import Mathlib.Algebra.Group.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Kernels

@[expose] public section
/-! # Central objects of `Vec_G^ω` in the matrix model -/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter ToricCenter

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The matrix of a left whiskering. -/
theorem mat_whiskerLeft_apply (W : VecG k ω) {X Y : VecG k ω} (f : X ⟶ Y) (w w' : W.ι)
    (x : X.ι) (y : Y.ι) :
    mat (W ◁ f) (w, x) (w', y) = (if w = w' then 1 else 0) * mat f x y := by
  rw [← mat_id_apply]
  rfl

/-- The matrix of a right whiskering. -/
theorem mat_whiskerRight_apply {X Y : VecG k ω} (f : X ⟶ Y) (W : VecG k ω) (x : X.ι)
    (y : Y.ι) (w w' : W.ι) :
    mat (f ▷ W) (x, w) (y, w') = mat f x y * (if w = w' then 1 else 0) := by
  rw [← mat_id_apply]
  rfl

/-- The matrix of a left whiskering by a line. -/
theorem mat_single_whiskerLeft (g : G) {X Y : VecG k ω} (f : X ⟶ Y) (a b : (single k ω g).ι)
    (x : X.ι) (y : Y.ι) : mat (single k ω g ◁ f) (a, x) (b, y) = mat f x y :=
  (mat_whiskerLeft_apply (single k ω g) f a b x y).trans (by rw [ite_eq_left rfl, one_mul])

/-- The matrix of a right whiskering by a line. -/
theorem mat_whiskerRight_single {X Y : VecG k ω} (f : X ⟶ Y) (g : G) (x : X.ι) (y : Y.ι)
    (a b : (single k ω g).ι) : mat (f ▷ single k ω g) (x, a) (y, b) = mat f x y :=
  (mat_whiskerRight_apply f (single k ω g) x y a b).trans (by rw [ite_eq_left rfl, mul_one])

/-- The basis vectors of the underlying object of a central object. -/
abbrev centerι (X : DrinfeldCenter (VecG k ω)) : Type :=
  ((forget (VecG k ω)).obj X).ι

/-- The degree of a basis vector of a central object. -/
noncomputable abbrev centerDeg (X : DrinfeldCenter (VecG k ω)) : centerι X → G :=
  ((forget (VecG k ω)).obj X).deg

/-- The matrix of the half-braiding at the line of degree `g`. -/
noncomputable def centerLineMat (X : DrinfeldCenter (VecG k ω)) (g : G) :
    Matrix (centerι X) (centerι X) k :=
  Matrix.of fun i j => mat (halfBraiding X (single k ω g)).hom (i, PUnit.unit) (PUnit.unit, j)

/-- The scalar that makes the matrices of a central object of degree `1` multiplicative. -/
def lineNorm (ω : mulCocycles₃ G kˣ) (g : G) : kˣ :=
  ω.1 1 1 g * ω.1 g 1 1

/-- The half-braiding at any object, in terms of the matrices at lines. -/
theorem mat_halfBraiding (X : DrinfeldCenter (VecG k ω)) (U : VecG k ω) (i : centerι X)
    (u u' : U.ι) (j : centerι X) :
    mat (halfBraiding X U).hom (i, u) (u', j) =
      if u = u' then centerLineMat X (U.deg u) i j else 0 := by
  classical
  have h := congrArg (fun f => mat f (i, PUnit.unit) (u', j))
    (halfBraiding_naturality X (incl U u))
  have hL : mat ((forget (VecG k ω)).obj X ◁ incl U u ≫ (halfBraiding X U).hom)
      (i, PUnit.unit) (u', j) = mat (halfBraiding X U).hom (i, u) (u', j) := by
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    simp [mat_whiskerLeft_apply, mat_incl]
  have hR : mat ((halfBraiding X (single k ω (U.deg u))).hom ≫
        incl U u ▷ (forget (VecG k ω)).obj X) (i, PUnit.unit) (u', j) =
      if u = u' then centerLineMat X (U.deg u) i j else 0 := by
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    by_cases huu : u = u' <;>
      simp [mat_whiskerRight_apply, mat_incl, huu, centerLineMat]
  exact hL.symm.trans (h.trans hR)

/-- A morphism of the centre intertwines the matrices at lines. -/
theorem mat_mul_centerLineMat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) (g : G) :
    mat ((forget (VecG k ω)).map f) * centerLineMat Y g =
      centerLineMat X g * mat ((forget (VecG k ω)).map f) := by
  classical
  refine Matrix.ext fun i j => ?_
  have h := congrArg (fun e => mat e (i, PUnit.unit) (PUnit.unit, j))
    (halfBraiding_comm f (single k ω g))
  have h' := ((mat_comp_tensor_apply _ _ _ _ _ _).symm.trans h).trans
    (mat_comp_tensor_apply _ _ _ _ _ _)
  refine Eq.trans ?_ (h'.trans ?_) <;>
    simp only [Matrix.mul_apply, centerLineMat, Matrix.of_apply, Fintype.sum_unique]
  · exact Finset.sum_congr rfl fun a _ =>
      congrArg (· * _) (mat_whiskerRight_single _ g i a _ _).symm
  · exact Finset.sum_congr rfl fun a _ =>
      congrArg (_ * ·) (mat_single_whiskerLeft g _ _ _ a j)

/-- The matrix at the unit line is diagonal. -/
theorem centerLineMat_one_apply (X : DrinfeldCenter (VecG k ω)) (i j : centerι X) :
    centerLineMat X 1 i j =
      if i = j then (lineNorm ω (centerDeg X i) : k) else 0 := by
  classical
  have h := congrArg
    (fun e : (forget (VecG k ω)).obj X ⊗ 𝟙_ (VecG k ω) ⟶
      𝟙_ (VecG k ω) ⊗ (forget (VecG k ω)).obj X => mat e (i, PUnit.unit) (PUnit.unit, j))
    (halfBraiding_unit_hom X)
  refine h.trans ?_
  rw [mat_rightUnitor_hom_comp, mat_leftUnitor_inv]
  by_cases hij : i = j
  · subst hij
    simp [lineNorm, centerDeg, mul_comm]
  · simp [hij]

end VecG

end TensorCat
