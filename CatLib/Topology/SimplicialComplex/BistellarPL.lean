/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Bistellar moves keep the piecewise linear homeomorphism type.
-/
public import CatLib.Topology.SimplicialComplex.PLEquivComposition
public import CatLib.Topology.SimplicialComplex.StellarPoint
public import CatLib.Topology.PiecewiseLinear.Bistellar

@[expose] public section
/-! # Bistellar moves and piecewise linear homeomorphisms -/

open Finset Geometry Geometry.SimplicialComplex

noncomputable section

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The standard realisation of a finite complex has finitely many faces. -/
theorem finite_faces_realisation {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite) :
    (onFinsupp (𝕜 := ℝ) P).faces.Finite :=
  hP.image _

/-- A complex whose faces are the images of those of a finite abstract complex under a map that is
one-to-one on the vertices is piecewise linearly homeomorphic to the standard realisation. -/
theorem nonempty_plEquiv_of_image {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite) (φ : ι → E)
    (K : SimplicialComplex ℝ E) (hinj : Set.InjOn φ {i | {i} ∈ P.faces})
    (hK : K.faces = (fun s => s.image φ) '' P.faces) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) K) :=
  ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation hP) (hK ▸ hP.image _) _
    (bijOn_linearCombination_space P φ K hinj hK)⟩

/-- Relabelling the vertices of a finite complex by a map that is one-to-one on them gives a
piecewise linearly homeomorphic realisation. -/
theorem nonempty_plEquiv_of_injOn {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite)
    {Q : PreAbstractSimplicialComplex κ} {f : ι → κ} (hf : Set.InjOn f {i | {i} ∈ P.faces})
    (hQ : Q.faces = (fun s => s.image f) '' P.faces) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q)) := by
  refine nonempty_plEquiv_of_image hP (fun i => Finsupp.single (f i) 1) _ ?_ ?_
  · exact fun i hi j hj h => hf hi hj (Finsupp.single_left_injective one_ne_zero h)
  · show (fun s : Finset κ => s.image _) '' Q.faces = _
    rw [hQ, Set.image_image]
    simp only [Finset.image_image, Function.comp_def]

end PreAbstractSimplicialComplex
