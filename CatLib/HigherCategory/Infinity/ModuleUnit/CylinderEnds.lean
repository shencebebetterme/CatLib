/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStructTruncated
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

@[expose] public section
/-! # The two ends of a cylinder -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

/-- The two ends of the cylinder on `K`. -/
def cylinderEnds (K : SSet.{u}) : (K ⊗ Δ[1]).Subcomplex where
  obj _ := {z | ∀ i, stdSimplex.asOrderHom z.2 i = stdSimplex.asOrderHom z.2 0}
  map f _ hz i := (hz (f.unop.toOrderHom i)).trans (hz (f.unop.toOrderHom 0)).symm

namespace cylinderEnds

variable {K T X : SSet.{u}}

/-- The inclusion of the end at `j`. -/
noncomputable def incl (K : SSet.{u}) (j : Fin 2) : K ⟶ (cylinderEnds K : SSet.{u}) :=
  Subcomplex.lift (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm j))) (by
    rintro d _ ⟨x, rfl⟩ i
    rfl)

/-- The end at `j` in the cylinder. -/
@[reassoc (attr := simp)]
theorem incl_ι (K : SSet.{u}) (j : Fin 2) :
    incl K j ≫ (cylinderEnds K).ι = lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm j)) :=
  Subcomplex.lift_ι _ _

/-- Every simplex of the ends lies in one of them. -/
theorem eq_incl {d : SimplexCategoryᵒᵖ} (z : (cylinderEnds K : SSet.{u}).obj d) :
    z = (incl K (stdSimplex.asOrderHom z.1.2 0)).app d z.1.1 :=
  Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun i => z.2 i))

/-- The map out of the ends with given restrictions. -/
def glue (f : Fin 2 → (K ⟶ X)) : (cylinderEnds K : SSet.{u}) ⟶ X where
  app d := ↾fun z => (f (stdSimplex.asOrderHom z.1.2 0)).app d z.1.1
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    have h := NatTrans.naturality_apply (f (stdSimplex.asOrderHom z.1.2 0)) φ z.1.1
    refine Eq.trans ?_ h
    exact congrArg (fun j => (f j).app d' (K.map φ z.1.1)) (z.2 (φ.unop.toOrderHom 0))

/-- The restriction of the map to the end at `j`. -/
@[reassoc (attr := simp)]
theorem incl_glue (f : Fin 2 → (K ⟶ X)) (j : Fin 2) : incl K j ≫ glue f = f j :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Two maps out of the ends are equal if they are equal on both. -/
theorem hom_ext₀ {g g' : (cylinderEnds K : SSet.{u}) ⟶ X}
    (h : ∀ j, incl K j ≫ g = incl K j ≫ g') : g = g' := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  rw [eq_incl z]
  exact congrArg (fun φ : K ⟶ X => φ.app d z.1.1) (h _)

end cylinderEnds

end SSet
