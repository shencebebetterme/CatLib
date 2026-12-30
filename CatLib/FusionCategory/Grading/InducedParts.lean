/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:40:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FiberParts
public import CatLib.FusionCategory.Grading.InducedWeights

/-! # Projection over a coset for a dominant tensor functor

For the induced grading the full preimage of a degree is a coset.
Its size is finite even when the original group is infinite. Neither
the source grading nor the induced grading has to be faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G)

/-- Enumerate the degrees in a left coset using the subgroup itself. -/
def cosetDegrees (H : Subgroup G) (g : G) : H ↪ G :=
  ⟨fun x => g * x.val, fun _ _ e => Subtype.ext (mul_left_cancel e)⟩

theorem cosetDegrees_cover (H : Subgroup G) [H.Normal] (g : G) (i : SimpleClass C) :
    QuotientGroup.mk' H (γ.degree i) = QuotientGroup.mk' H g ↔
      ∃ x : H, γ.degree i = cosetDegrees H g x := by
  rw [eq_comm]
  refine (show QuotientGroup.mk' H g = QuotientGroup.mk' H (γ.degree i) ↔
    g⁻¹ * γ.degree i ∈ H from QuotientGroup.eq).trans ?_
  constructor
  · intro h
    exact ⟨⟨_,h⟩,(mul_inv_cancel_left g _).symm⟩
  · rintro ⟨x,hx⟩
    rw [hx]
    change g⁻¹ * (g * x.val) ∈ H
    rw [inv_mul_cancel_left]
    exact x.property

variable (F : C ⥤ D) [F.Additive] [F.Monoidal]
    [(γ.degreeKernel (TensorConstituents.ofFunctor k F).toTensorRelation).Normal]
    (dom : IsDominant F)
local notation "R" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
local notation "s" => TensorConstituents.surjective_of_dominant k F dom
local notation "d" => inducedGrading γ (R) (s)
local notation "K" => degreeKernel γ (R)
local notation "π" => QuotientGroup.mk' (K)

theorem graded_induced (i : SimpleClass C) :
    (d).component k D ((π) (γ.degree i)) (F.obj i.rep) :=
  fun _ h => γ.induced_degree (R) (s) h

variable [Fintype (γ.degreeKernel (TensorConstituents.ofFunctor k F).toTensorRelation)] (g : G)

/-- The induced component projection of an image is the image of the
sum of all projections over the same coset. -/
theorem degreeProjector_induced (X : C) :
    ((d).degreeProjector ((π) g)).app (F.obj X) =
      F.map (∑ x : K, (γ.degreeProjector (g * x.val)).app X) :=
  γ.degreeProjector_image (π) _ (cosetDegrees (K) g) (γ.cosetDegrees_cover (K) g)
    (d) F (γ.graded_induced F dom) X

local notation "P" => fiberPart γ (π) ((π) g) (cosetDegrees (K) g) (cosetDegrees_cover γ (K) g)

/-- The induced component is the image of the biproduct indexed by the coset. -/
def inducedPartIso :
    SupportedPart.projection (P) ⋙ F ≅
      F ⋙ SupportedPart.projection ((d).homogeneousPart ((π) g)) :=
  γ.fiberPartIso (π) _ _ _ (d) F (γ.graded_induced F dom)

theorem homogeneousPart_fpDim_induced (X : C) :
    fusionFPDim k ((d).homogeneousPart ((π) g) (F.obj X)).obj =
      ∑ x : K, fusionFPDim k (γ.homogeneousPart (g * x.val) X).obj :=
  γ.homogeneousPart_fpDim_image (π) _ (cosetDegrees (K) g) (γ.cosetDegrees_cover (K) g)
    (d) F (γ.graded_induced F dom) X

variable {V : D ⥤ C} (a : F ⊣ V)

include a in
theorem degreeProjector_induced_adjoint (Y : D) :
    V.map (((d).degreeProjector ((π) g)).app Y) =
      ∑ x : K, (γ.degreeProjector (g * x.val)).app (V.obj Y) :=
  γ.degreeProjector_adjoint (π) _ (cosetDegrees (K) g) (γ.cosetDegrees_cover (K) g)
    (d) F (γ.graded_induced F dom) a Y

/-- The full coset in a right adjoint is the right adjoint of the
quotient part. This is natural on the whole target category. -/
def inducedAdjointPartIso :
    SupportedPart.projection ((d).homogeneousPart ((π) g)) ⋙ V ≅
      V ⋙ SupportedPart.projection (P) :=
  γ.adjointFiberPartIso (π) _ _ _ (d) F (γ.graded_induced F dom) a

end CatLib.FusionGrading
