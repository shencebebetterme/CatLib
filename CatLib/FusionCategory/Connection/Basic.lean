/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:17:50 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Horizontal and vertical edges in a linear category

The vertices are orthogonal Schur objects. The horizontal translation
may have multiplicities, while the vertical translation is supported
on a directed graph with at most one edge from one vertex to another.
The crossing matrices express the same maps in the two orders of travel.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (𝕜 : Type*) [Field 𝕜] {I C : Type*} [Category* C] [Preadditive C] [Linear 𝕜 C]

/-- A family of mutually orthogonal Schur objects. No generation
assumption on the ambient category is needed. -/
structure Basis (V : I → C) : Prop where
  scalars (i : I) : Function.Bijective (algebraMap 𝕜 (End (V i)))
  orthogonal {i j : I} (ne : i ≠ j) (f : V i ⟶ V j) : f = 0

namespace Basis
variable {𝕜} {V : I → C} (s : Basis 𝕜 V)

theorem of_generators (q : SchurGenerators 𝕜 I C) : Basis 𝕜 q.obj :=
  ⟨q.scalars,q.orthogonal⟩

/-- The endomorphism space of each vertex is identified with the scalar field. -/
def scale (i : I) : 𝕜 ≃ₗ[𝕜] (V i ⟶ V i) :=
  (AlgEquiv.ofBijective (Algebra.ofId 𝕜 (End (V i))) (s.scalars i)).toLinearEquiv ≪≫ₗ
    End.linearEquiv

theorem scale_apply (i : I) (a : 𝕜) : s.scale i a = a • 𝟙 (V i) := rfl

theorem recover (i : I) (f : V i ⟶ V i) : (s.scale i).symm f • 𝟙 (V i) = f :=
  (s.scale i).apply_symm_apply f

end Basis

variable [Fintype I]

/-- Matrix units for the horizontal edges `V x ⟶ V y` of multiplicity `d x y`. -/
structure Horizontal (V : I → C) (X : C ⥤ C) (d : I → I → ℕ) where
  into : ∀ x y, Fin (d x y) → (V y ⟶ X.obj (V x))
  out : ∀ x y, Fin (d x y) → (X.obj (V x) ⟶ V y)
  dual : ∀ x y a b, into x y a ≫ out x y b = if a = b then 𝟙 _ else 0
  resolve : ∀ x, ∑ y, ∑ a, out x y a ≫ into x y a = 𝟙 _

/-- Matrix units for the vertical edges, extended by zero off the graph. -/
structure Vertical (V : I → C) (G : C ⥤ C) (R : I → I → Prop) where
  into : ∀ x y, V y ⟶ G.obj (V x)
  out : ∀ x y, G.obj (V x) ⟶ V y
  dual : ∀ x y, R x y → into x y ≫ out x y = 𝟙 _
  zero : ∀ x y, ¬ R x y → into x y = 0 ∧ out x y = 0
  resolve : ∀ x, ∑ y, out x y ≫ into x y = 𝟙 _

/-- Direct crossings have the horizontal edge on the row side. -/
abbrev Direct (d : I → I → ℕ) :=
  ∀ x j v k, Fin (d x j) → Fin (d v k) → 𝕜

/-- Inverse crossings have the horizontal edge on the column side. -/
abbrev Inverse (d : I → I → ℕ) :=
  ∀ x j v k, Fin (d v k) → Fin (d x j) → 𝕜

variable {V : I → C} {X G : C ⥤ C} {d : I → I → ℕ} {R : I → I → Prop}

/-- The two matrix expansions of an isomorphism
`χ.hom.app A : X.obj (G.obj A) ⟶ G.obj (X.obj A)`. -/
structure Crossing (h : Horizontal V X d) (g : Vertical V G R) (χ : G ⋙ X ≅ X ⋙ G) where
  D : Direct 𝕜 d
  E : Inverse 𝕜 d
  d_zero : ∀ x j v k, ¬ (R x v ∧ R j k) → ∀ t b, D x j v k t b = 0
  e_zero : ∀ x j v k, ¬ (R x v ∧ R j k) → ∀ b t, E x j v k b t = 0
  direct : ∀ x j k t, χ.hom.app (V x) ≫ G.map (h.out x j t) ≫ g.out j k =
    ∑ v, ∑ b, D x j v k t b • (X.map (g.out x v) ≫ h.out v k b)
  inverse : ∀ x v k b, χ.inv.app (V x) ≫ X.map (g.out x v) ≫ h.out v k b =
    ∑ j, ∑ t, E x j v k b t • (G.map (h.out x j t) ≫ g.out j k)

end CatLib.Connection
