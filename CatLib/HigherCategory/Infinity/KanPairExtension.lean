/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.KanFibrewise
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

@[expose] public section
/-! # Extension of maps along a homotopy equivalence of Kan complexes -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen CartesianMonoidalCategory

namespace InfinityCat

/-- The simplex of dimension `k` of the simplicial set of maps from `X` to `W` given by a map
from `X ⊗ Δ[k]` to `W`. -/
noncomputable def mapSimplex {X W : SSet.{u}} {k : ℕ} (m : X ⊗ Δ[k] ⟶ W) :
    ((ihom X).obj W) _⦋k⦌ :=
  yonedaEquiv (MonoidalClosed.curry m)

/-- A map from `X ⊗ Δ[k]` to `W` is determined by its simplex of the simplicial set of maps. -/
theorem mapSimplex_injective {X W : SSet.{u}} {k : ℕ} :
    Function.Injective (mapSimplex (X := X) (W := W) (k := k)) :=
  yonedaEquiv.injective.comp (MonoidalClosed.curry_injective)

/-- Every simplex of dimension `k` of the simplicial set of maps from `X` to `W` is given by a
map from `X ⊗ Δ[k]` to `W`. -/
theorem mapSimplex_surjective {X W : SSet.{u}} {k : ℕ} :
    Function.Surjective (mapSimplex (X := X) (W := W) (k := k)) := by
  intro x
  refine ⟨MonoidalClosed.uncurry (yonedaEquiv.symm x), ?_⟩
  unfold mapSimplex
  rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

/-- The faces of the simplex of a map from `X ⊗ Δ[k + 1]` are the simplices of its
restrictions to the faces of `Δ[k + 1]`. -/
theorem δ_mapSimplex {X W : SSet.{u}} {k : ℕ} (m : X ⊗ Δ[k + 1] ⟶ W) (j : Fin (k + 2)) :
    ((ihom X).obj W).δ j (mapSimplex m) = mapSimplex (X ◁ stdSimplex.δ j ≫ m) := by
  unfold mapSimplex
  rw [MonoidalClosed.curry_natural_left]
  exact (stdSimplex.yonedaEquiv_δ_comp _ j).symm

/-- Restriction along a map `i` into `X` sends the simplex of a map from `X ⊗ Δ[k]` to the
simplex of its composite with `i`. -/
theorem pre_app_mapSimplex {X X' W : SSet.{u}} {k : ℕ} (i : X' ⟶ X) (m : X ⊗ Δ[k] ⟶ W) :
    ((MonoidalClosed.pre i).app W).app _ (mapSimplex m) = mapSimplex (i ▷ Δ[k] ≫ m) := by
  unfold mapSimplex
  rw [← MonoidalClosed.curry_pre_app]
  rfl

/-- The projection from `X ⊗ Δ[0]` to `X` is an isomorphism. -/
theorem isIso_fst_stdSimplex_zero (X : SSet.{u}) : IsIso (fst X (Δ[0] : SSet.{u})) := by
  refine ⟨lift (𝟙 X) (stdSimplex.isTerminalObj₀.from _), ?_, lift_fst _ _⟩
  ext : 1
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The vertex of the simplicial set of maps from `X` to `W` given by a map. -/
noncomputable def mapVertex {X W : SSet.{u}} (F : X ⟶ W) : ((ihom X).obj W) _⦋0⦌ :=
  mapSimplex (fst X Δ[0] ≫ F)

/-- The vertices of the simplicial set of maps from `X` to `W` are the maps from `X` to
`W`. -/
theorem mapVertex_bijective {X W : SSet.{u}} :
    Function.Bijective (mapVertex (X := X) (W := W)) := by
  have := isIso_fst_stdSimplex_zero X
  refine ⟨fun F F' h => (cancel_epi (fst X (Δ[0] : SSet.{u}))).1 (mapSimplex_injective h),
    fun v => ?_⟩
  obtain ⟨m, rfl⟩ := mapSimplex_surjective v
  exact ⟨inv (fst X (Δ[0] : SSet.{u})) ≫ m, by unfold mapVertex; rw [IsIso.hom_inv_id_assoc]⟩

/-- The inclusion of the face of `Δ[1]` opposite to the vertex `1`, times `X`, is the inclusion
of `X` at the vertex `0`. -/
theorem whiskerLeft_stdSimplex_δ_one (X : SSet.{u}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  ext : 1
  · simp
  · simp
    ext d x
    apply stdSimplex.objEquiv.injective
    ext i
    change ((SimplexCategory.δ (1 : Fin 2)) ((stdSimplex.objEquiv x.2) i) : ℕ) = 0
    have h0 : ((stdSimplex.objEquiv x.2) i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h0]
    rfl

/-- The inclusion of the face of `Δ[1]` opposite to the vertex `0`, times `X`, is the inclusion
of `X` at the vertex `1`. -/
theorem whiskerLeft_stdSimplex_δ_zero (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ (ι₁ : X ⟶ X ⊗ Δ[1]) := by
  ext : 1
  · simp
  · simp
    ext d x
    apply stdSimplex.objEquiv.injective
    ext i
    change ((SimplexCategory.δ (0 : Fin 2)) ((stdSimplex.objEquiv x.2) i) : ℕ) = 1
    have h0 : ((stdSimplex.objEquiv x.2) i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h0]
    rfl

/-- The origin of the edge of a homotopy is the vertex of its restriction to the vertex `0`. -/
theorem δ_one_mapSimplex {X W : SSet.{u}} (m : X ⊗ Δ[1] ⟶ W) :
    ((ihom X).obj W).δ 1 (mapSimplex m) = mapVertex (ι₀ ≫ m) := by
  rw [δ_mapSimplex, whiskerLeft_stdSimplex_δ_one]
  rfl

/-- The end of the edge of a homotopy is the vertex of its restriction to the vertex `1`. -/
theorem δ_zero_mapSimplex {X W : SSet.{u}} (m : X ⊗ Δ[1] ⟶ W) :
    ((ihom X).obj W).δ 0 (mapSimplex m) = mapVertex (ι₁ ≫ m) := by
  rw [δ_mapSimplex, whiskerLeft_stdSimplex_δ_zero]
  rfl

/-- Restriction along a map `i` into `X` sends the vertex of a map to the vertex of its
composite with `i`. -/
theorem pre_app_mapVertex {X X' W : SSet.{u}} (i : X' ⟶ X) (F : X ⟶ W) :
    ((MonoidalClosed.pre i).app W).app _ (mapVertex F) = mapVertex (i ≫ F) := by
  unfold mapVertex
  rw [pre_app_mapSimplex]
  rfl

end InfinityCat
