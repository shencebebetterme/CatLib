/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.Cofinal
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

@[expose] public section
/-! # Connected components of products and of homotopy equivalences -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- Homotopic maps agree on connected components. -/
theorem mapπ₀_eq_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) (c : π₀ X) :
    mapπ₀ f c = mapπ₀ g c := by
  induction c using π₀.rec with
  | mk x =>
    let s : (X ⊗ Δ[1]) _⦋1⦌ :=
      ((Edge.id x).edge, stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)))
    refine π₀.sound (Edge.mk (H.h.app _ s) ?_ ?_)
    · refine ((NatTrans.naturality_apply H.h (SimplexCategory.δ 1).op s).symm.trans ?_).trans
        (congrArg (fun φ : X ⟶ Y => φ.app (op ⦋0⦌) x) H.h₀)
      exact congrArg (H.h.app _) (Prod.ext (Edge.id x).src_eq
        (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    · refine ((NatTrans.naturality_apply H.h (SimplexCategory.δ 0).op s).symm.trans ?_).trans
        (congrArg (fun φ : X ⟶ Y => φ.app (op ⦋0⦌) x) H.h₁)
      exact congrArg (H.h.app _) (Prod.ext (Edge.id x).tgt_eq
        (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))

/-- A homotopy equivalence is a bijection on connected components. -/
theorem IsHomotopyEquivalence.bijective_mapπ₀ {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) :
    Function.Bijective (mapπ₀ f) := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hf
  refine Function.bijective_iff_has_inverse.2 ⟨mapπ₀ g, fun c => ?_, fun c => ?_⟩
  · rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H, mapπ₀_id_apply]
  · rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H', mapπ₀_id_apply]

end InfinityCat
