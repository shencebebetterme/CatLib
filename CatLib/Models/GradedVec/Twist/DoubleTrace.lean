/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:13:18 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.CyclicTrace
public import CatLib.Models.GradedVec.Twist.DoubleRibbon
public import CatLib.FusionCategory.Center.InductionMarkovTrace
public import Mathlib.LinearAlgebra.Trace

/-! # Categorical trace in the graded model of the twisted double

The ordinary traces on the homogeneous pieces form a cyclic trace. They agree
with the normalized pivot on lines and hence on all graded endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
universe u

namespace GradedVec
variable {G k : Type u} [Field k] [Fintype G]

/-- The total trace of a graded endomorphism f is ∑_g tr(f_g). -/
def totalTrace (V : GradedVec k G) : (V ⟶ V) →ₗ[k] k where
  toFun f := ∑ g : G, LinearMap.trace k _ (f.hom.app ⟨g⟩).hom
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => map_add _ _ _
  map_smul' c f := by
    rw [RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

theorem totalTrace_cyclic {V W : GradedVec k G} (f : V ⟶ W) (g : W ⟶ V) :
    totalTrace V (f ≫ g) = totalTrace W (g ≫ f) :=
  Finset.sum_congr rfl fun a _ =>
    LinearMap.trace_comp_comm' (f.hom.app ⟨a⟩).hom (g.hom.app ⟨a⟩).hom

theorem totalTrace_id (V : GradedVec k G) :
    totalTrace V (𝟙 V) = ∑ g : G, (Module.finrank k (V.obj.obj ⟨g⟩) : k) :=
  Finset.sum_congr rfl fun a _ => LinearMap.trace_id k (V.obj.obj ⟨a⟩)

end GradedVec

namespace TwistedGradedVec
open GradedVec
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω)

/-- For the normalized pivot, Tr_p(f) = ∑_g tr(f_g) on all graded endomorphisms. -/
theorem pivotalTrace_eq_totalTrace (V : TwistedGradedVec ω h) (f : V ⟶ V) :
    quantumDimension ℂ (f ≫ (normalizedPivot h).iso.hom.app V) = totalTrace V f := by
  let p := normalizedPivot h
  let t (Y : TwistedGradedVec ω h) :=
    (quantumDimensionLinear ℂ Y).comp (Linear.rightComp ℂ Y (p.iso.hom.app Y))
  have ss := IsMultifusionCategory.semisimple (k := ℂ) V
  refine ss.cyclic_trace_ext t (fun Y => totalTrace Y) ?_ (fun f g => totalTrace_cyclic f g) ?_ f
  · intro A B a b
    apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := TwistedGradedVec ω h)).symm
    exact End.ext (pivotalEndTrace_cyclic p a b)
  · intro Y _
    change quantumDimension ℂ (𝟙 Y ≫ p.iso.hom.app Y) = _
    rw [Category.id_comp]
    exact (pivotalDimension_eq_sum h Y).trans (totalTrace_id Y).symm

attribute [local instance] centerRigid fusionCategory_center

/-- In the spherical center the trace of any central map equals the sum
of its ordinary traces on the flux subspaces. -/
theorem centerTrace_eq_totalTrace (Z : Center (TwistedGradedVec ω h)) (f : Z ⟶ Z) :
    ribbonTrace ℂ (centerRibbon h) Z f = totalTrace Z.1 f.f :=
  (InductionTrace.ribbonTrace_eq_underlying (normalizedPivot h) (centerRibbon h)
    (centerBraidingTwist_induced _) f).trans (pivotalTrace_eq_totalTrace h _ _)

end TwistedGradedVec
end CatLib
