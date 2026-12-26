/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Composition of piecewise linear maps and of piecewise linear homeomorphisms.
-/
public import CatLib.Topology.SimplicialComplex.PLComposition
public import CatLib.Topology.PiecewiseLinear.CombinatorialManifold.Basic

@[expose] public section
/-!
# Composition of piecewise linear homeomorphisms

* `Geometry.SimplicialComplex.IsPLMap.comp`: a composite of piecewise linear maps is piecewise
  linear.
* `Geometry.SimplicialComplex.PLEquiv.trans`, `Geometry.SimplicialComplex.PLEquiv.symm`:
  piecewise linear homeomorphisms compose and can be inverted.
-/

noncomputable section

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- **A composition of piecewise linear maps is piecewise linear.** -/
theorem IsPLMap.comp {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {g : L.space → G} (hg : L.IsPLMap g) {f : K.space → L.space}
    (hf : K.IsPLMap fun x => (f x : F)) : K.IsPLMap fun x => g (f x) :=
  ⟨hf.1, exists_subdivision_comp f g hf.2 hg.2⟩

/-- Piecewise linear homeomorphism is transitive. -/
def PLEquiv.trans {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {M : SimplicialComplex ℝ G} (e : PLEquiv K L) (e' : PLEquiv L M) : PLEquiv K M where
  toEquiv := e.toEquiv.trans e'.toEquiv
  isPLMap_toFun := IsPLMap.comp e'.isPLMap_toFun e.isPLMap_toFun
  isPLMap_invFun := IsPLMap.comp e.isPLMap_invFun e'.isPLMap_invFun

/-- The inverse of a piecewise linear homeomorphism. -/
def PLEquiv.symm {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (e : PLEquiv K L) :
    PLEquiv L K where
  toEquiv := e.toEquiv.symm
  isPLMap_toFun := e.isPLMap_invFun
  isPLMap_invFun := e.isPLMap_toFun

end Geometry.SimplicialComplex
