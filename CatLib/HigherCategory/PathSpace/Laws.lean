/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.PathSpace
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

@[expose] public section
/-! # The path space of a simplicial set: end points and naturality -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {K Z Z' : SSet.{u}}

/-- The inclusion `K ⟶ Δ[1] ⊗ K` at the vertex `i` of `Δ[1]`. -/
noncomputable def pathSpace.incl (K : SSet.{u}) (i : Fin 2) : K ⟶ Δ[1] ⊗ K :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 K)

/-- The end point of a family of paths `φ : K ⟶ Z^{Δ[1]}` is the restriction of the adjoint map
`Δ[1] ⊗ K ⟶ Z` to the corresponding end of the cylinder. -/
theorem pathSpace.comp_ev (φ : K ⟶ pathSpace Z) (i : Fin 2) :
    φ ≫ pathSpace.ev Z i = pathSpace.incl K i ≫ MonoidalClosed.uncurry φ := by
  have h1 : φ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z)) =
      pathSpace.incl K i ≫ (Δ[1] ◁ φ) := by
    ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
  rw [pathSpace.ev, ← Category.assoc, h1, Category.assoc, MonoidalClosed.uncurry_eq]

/-- End point evaluation is natural in the simplicial set. -/
@[reassoc]
theorem pathSpace.map_ev (γ : Z ⟶ Z') (i : Fin 2) :
    (ihom Δ[1]).map γ ≫ pathSpace.ev Z' i = pathSpace.ev Z i ≫ γ := by
  have h1 : (ihom Δ[1]).map γ ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z')) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z)) ≫
        (Δ[1] ◁ (ihom Δ[1]).map γ) := by
    ext : 1 <;> simp [SSet.comp_const]
  rw [pathSpace.ev, ← Category.assoc, h1, Category.assoc, ihom.ev_naturality, pathSpace.ev,
    Category.assoc]

/-- The constant path map is natural in the simplicial set. -/
@[reassoc]
theorem pathSpace.const_map (γ : Z ⟶ Z') :
    pathSpace.const Z ≫ (ihom Δ[1]).map γ = γ ≫ pathSpace.const Z' := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.const, pathSpace.const, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  simp

/-- The vertex `i` of the interval `Δ[1]`, as a map from the point. -/
abbrev intervalVertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

/-- The map `Δ[1] ⟶ K` of an edge of a simplicial set sends the vertex `0` to the source of the
edge. -/
theorem intervalVertex_zero_comp_edge {K : SSet.{u}} {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const x := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    e.src_eq, SSet.yonedaEquiv_symm_zero]

/-- The map `Δ[1] ⟶ K` of an edge of a simplicial set sends the vertex `1` to the target of the
edge. -/
theorem intervalVertex_one_comp_edge {K : SSet.{u}} {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    intervalVertex 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const y := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    e.tgt_eq, SSet.yonedaEquiv_symm_zero]

end HigherCat
