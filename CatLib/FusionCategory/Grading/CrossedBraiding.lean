/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:50:24 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedFrame
public import CatLib.FusionCategory.Grading.HomogeneousEnvelope
public import CatLib.CategoryTheory.Linear.BraidedGenerators
public import CatLib.CategoryTheory.Monoidal.FactorBraiding

/-! # Braiding a crossed product from homogeneous crossings

Galindo, *Crossed product tensor categories*, Theorem 5.4 in tensor
coordinates. We allow non-strict tensor products and any choice of lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1

/-- The braiding on all sums is determined exactly by that on the homogeneous objects. -/
def homogeneousBraiding : BraidedCategory C ≃ BraidedCategory γ.Homogeneous :=
  γ.homogeneousGenerators.braidingEquiv

theorem homogeneousBraiding_apply (b : BraidedCategory C) (X Y : γ.Homogeneous) :
    γ.homogeneousInclusion.mapIso
      (@BraidedCategory.braiding _ _ _ (γ.homogeneousBraiding b) X Y) = β_ X.obj Y.obj := by
  apply Iso.ext
  have e := γ.homogeneousGenerators.restrict_map b X Y
  change 𝟙 (X.obj ⊗ Y.obj) ≫ _ = (β_ X.obj Y.obj).hom ≫ 𝟙 _ at e
  rw [Category.id_comp, Category.comp_id] at e
  exact e

/-- Extensions of a specified braiding on the neutral component. -/
def ExtendsNeutral (c : BraidedCategory (D)) (b : BraidedCategory C) : Prop :=
  ∀ V W : D, β_ V.obj W.obj = (γ.component k C 1).ι.mapIso (β_ V W)

variable {γ}
namespace Frame
variable (P : γ.Frame)

def factors : TensorFactors γ.Homogeneous (γ.Component 1) G where
  first := γ.tagComponent
  second g := γ.tagComponent (P.line g)
  left X := (P.chart X.degree).toFunctor.asEquivalence.inverse.obj ⟨X.obj,X.member⟩
  right X := X.degree
  decompose X := InducedCategory.isoMk ((γ.component k C X.degree).ι.mapIso
    ((P.chart X.degree).toFunctor.asEquivalence.counitIso.symm.app ⟨X.obj,X.member⟩))

def neutral (c : BraidedCategory (D)) (V W : D) :
    P.factors.first V ⊗ P.factors.first W ≅ P.factors.first W ⊗ P.factors.first V :=
  InducedCategory.isoMk ((γ.component k C 1).ι.mapIso (β_ V W))

theorem over_iff (c : BraidedCategory (D)) (b : BraidedCategory C) :
    γ.ExtendsNeutral c b ↔ TensorFactors.Over (P := P.factors) (P.neutral c)
      (γ.homogeneousBraiding b) := by
  apply forall_congr'
  intro V
  apply forall_congr'
  intro W
  let e := γ.homogeneousBraiding_apply b (P.factors.first V) (P.factors.first W)
  constructor
  · intro h
    exact Iso.ext (γ.homogeneousInclusion.map_injective (congrArg Iso.hom (e.trans h)))
  · intro h
    exact e.symm.trans (congrArg γ.homogeneousInclusion.mapIso h)

/-- Two families of neutral-line crossings and one of line-line crossings.
The tests in `Triple.Valid` involve only homogeneous objects and their maps. -/
def braidingClassification (c : BraidedCategory (D)) :
    {b : BraidedCategory C // γ.ExtendsNeutral c b} ≃
      {t : P.factors.Triple // t.Valid (P.neutral c)} :=
  (γ.homogeneousBraiding.subtypeEquiv (P.over_iff c)).trans
    (TensorFactors.classification (P := P.factors) (P.neutral c))

end Frame
end CatLib.FusionGrading
