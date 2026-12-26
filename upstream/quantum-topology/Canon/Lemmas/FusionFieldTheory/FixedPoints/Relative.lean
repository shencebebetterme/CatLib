/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Equivariant maps from a free simplicial set, one obstruction at a time.
-/
public import Canon.Lemmas.HigherCat.FreeEquivariantLift
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.LiftingProperties.Basic

@[expose] public section
/-! # Equivariant maps out of a free simplicial set through an auxiliary one -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory

variable {G P Y' Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y'] [ModObj G Y]

/-- The map of orbits of products given by an equivariant map, in one dimension. -/
def orbitMapApp (P : SSet.{u}) [ModObj G P] (φ : Y' ⟶ Y) [IsModHom G φ] (c : SimplexCategoryᵒᵖ) :
    (orbitProd G P Y').obj c → (orbitProd G P Y).obj c :=
  letI := tensorModObj G P Y'
  Quot.lift (fun x : (P ⊗ Y').obj c => orbitPair G P Y x.1 (φ.app c x.2))
    (fun x x' h => by
      obtain ⟨g, rfl⟩ := h
      obtain ⟨p, y⟩ := x
      change orbitPair G P Y p (φ.app c y) =
        orbitPair G P Y (smulApp G P g p) (φ.app c (smulApp G Y' g y))
      rw [(isModHom_iff_smulApp G Y' Y φ).1 inferInstance c g y, orbitPair_smul])

/-- The map of orbits of products given by an equivariant map of the second factors. -/
def orbitMap (P : SSet.{u}) [ModObj G P] (φ : Y' ⟶ Y) [IsModHom G φ] :
    orbitProd G P Y' ⟶ orbitProd G P Y where
  app c := ↾(orbitMapApp P φ c)
  naturality c d θ := by
    let _ := tensorModObj G P Y'
    ext x
    induction x using Quot.ind with
    | _ x =>
      exact congrArg (orbitPair G P Y (P.map θ x.1))
        (NatTrans.naturality_apply φ θ x.2)

/-- The map of orbits takes the orbit of a pair to the orbit of its image. -/
theorem orbitMap_app_orbitPair (φ : Y' ⟶ Y) [IsModHom G φ] {c : SimplexCategoryᵒᵖ} (p : P.obj c)
    (y : Y'.obj c) :
    (orbitMap P φ).app c (orbitPair G P Y' p y) = orbitPair G P Y p (φ.app c y) :=
  rfl

/-- The map of orbits lies over the orbits of the first factor. -/
theorem orbitMap_orbitFst (φ : Y' ⟶ Y) [IsModHom G φ] :
    orbitMap P φ ≫ orbitFst G P Y = orbitFst G P Y' := by
  ext c x
  induction x using Quot.ind with
  | _ x =>
    let _ := tensorModObj G P Y
    exact congrArg ((orbitFst G P Y).app c) (orbitMap_app_orbitPair φ x.1 x.2)

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
include hfree

end FusionFieldTheory
