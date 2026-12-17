/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:24:39 +08:00
-/
module

public import CatLib.Models.GradedVec.Line

/-! # A single homogeneous line in each degree of a finite set

For a finite support S, the fibre of the graded space L(S) is k at g ∈ S
and zero elsewhere. Its fibre dimensions characterize L(S) up to isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory
open scoped Classical
universe u
variable (k : Type u) [Field k] {G : Type u}

/-- The graded space ⨁_{g∈S} k_g has as its g-fibre the functions (g ∈ S) → k. -/
def supportedLines (S : Set G) (finite : S.Finite) : GradedVec k G := by
  let V (g : G) := ModuleCat.of k (PLift (g ∈ S) → k)
  refine ⟨Discrete.functor V, finite.subset ?_, fun g => ?_⟩
  · intro g nz
    by_contra h
    let : IsEmpty (PLift (g ∈ S)) := ⟨fun e => h e.down⟩
    exact not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton (PLift (g ∈ S) → k)) nz
  · change Module.Finite k (PLift (g ∈ S) → k)
    infer_instance

/-- The fibre dimension of ⨁_{g∈S} k_g at g is the indicator of S. -/
theorem supportedLines_finrank (S : Set G) (finite : S.Finite) (g : G) :
    Module.finrank k ((supportedLines k S finite).obj.obj ⟨g⟩) = if g ∈ S then 1 else 0 := by
  change Module.finrank k (PLift (g ∈ S) → k) = _
  by_cases h : g ∈ S
  · let : Unique (PLift (g ∈ S)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp [h]
  · let : IsEmpty (PLift (g ∈ S)) := ⟨fun e => h e.down⟩
    simp [h]

/-- If dim X_g = 1 on S and 0 outside S, choose fibrewise linear isomorphisms
to obtain an isomorphism X ≅ ⨁_{g∈S} k_g of graded vector spaces. -/
def isoSupportedLines (X : GradedVec k G) (S : Set G) (finite : S.Finite)
    (dim : ∀ g, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ S then 1 else 0) :
    X ≅ supportedLines k S finite :=
  ObjectProperty.isoMk _ (Discrete.natIso fun ⟨g⟩ =>
    (LinearEquiv.ofFinrankEq _ _ ((dim g).trans (supportedLines_finrank k S finite g).symm)).toModuleIso)

end CatLib.GradedVec
