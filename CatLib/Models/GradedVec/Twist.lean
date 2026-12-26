/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Categories
public import CatLib.Models.GradedVec.Twist.Coherence
public import CatLib.Models.GradedVec.Twist.Maps

/-! # The monoidal category of cocycle-twisted graded vector spaces

The tensor product and unit of `Vec_G^ω` are those of ordinary graded spaces.
EGNO's unit constraints allow an arbitrary multiplicative three-cocycle.

`Twist.Maps` constructs the associator and unit maps, and `Twist.Coherence` proves their
pentagon and triangle on homogeneous vectors. The instances for `TwistedGradedVec ω hω`
below use the restricted monoidal structure and the simple lines from `Categories`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib.GradedVec

universe u
section Diagrams
variable (k G : Type u) [CommRing k] [Group G]
variable (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)

attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- Homogeneous tensors compute the twisted associator in every degree. -/
theorem twistAssociator_homogeneous :
    IsHomogeneousAssociator ω (fun X Y Z ↦ (twistAssociator ω X Y Z).hom) := by
  intro X Y Z a b c ab g hab hg x y z
  exact twistAssociator_hom_pureTensor ω X Y Z hab hg x y z

/-- Twisted convolution on all `G`-graded diagrams of `k`-modules, with arbitrary
support and dimensions. The pentagon follows from the cocycle equation, and the triangle
from its specialization at two identity degrees. `twistedMonoidal` restricts this
construction to finite-dimensional spaces. -/
@[instance_reducible] def twistedDiagramMonoidal : MonoidalCategory (Discrete G ⥤ ModuleCat.{u} k) :=
  { diagramConvolution k G with
    associator := twistAssociator ω
    leftUnitor := twistLeftUnitor ω
    rightUnitor := twistRightUnitor ω
    associator_naturality := by
      intro X Y Z X' Y' Z' f g h
      apply leftTriple_ext X Y Z
      intro a b c x y z
      dsimp only
      simp only [NatTrans.comp_app, ModuleCat.comp_apply, tensorHom_pureTensor,
        twistAssociator_hom_pureTensor, map_smul]
    leftUnitor_naturality := by
      intro X Y f
      apply NatTrans.ext
      funext ⟨g⟩
      simp [Linear.comp_smul, Linear.smul_comp]
    rightUnitor_naturality := by
      intro X Y f
      apply NatTrans.ext
      funext ⟨g⟩
      simp [Linear.comp_smul, Linear.smul_comp]
    pentagon := pentagon_of_homogeneous_associator ω _ hω (twistAssociator_homogeneous k G ω)
    triangle := triangle_of_homogeneous_associator ω _ hω (twistAssociator_homogeneous k G ω)
      _ _ (by intros; simp) (by intros; simp) }

end Diagrams

variable (k G : Type u) [Field k] [Group G]
variable (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- Finite graded spaces have the ordinary convolution bifunctor and unit object.
Only α, λ and ρ change. Their coherence follows by forgetting to graded diagrams. -/
@[instance_reducible] def twistedMonoidal : MonoidalCategory (GradedVec k G) :=
  { monoidal k G with
    associator := fun X Y Z => ObjectProperty.isoMk (IsFinite k G) (twistAssociator ω X.obj Y.obj Z.obj)
    leftUnitor := fun X => ObjectProperty.isoMk (IsFinite k G) (twistLeftUnitor ω X.obj)
    rightUnitor := fun X => ObjectProperty.isoMk (IsFinite k G) (twistRightUnitor ω X.obj)
    associator_naturality := fun f g h => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal k G ω hω).associator_naturality f.hom g.hom h.hom
    leftUnitor_naturality := fun f => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal k G ω hω).leftUnitor_naturality f.hom
    rightUnitor_naturality := fun f => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal k G ω hω).rightUnitor_naturality f.hom
    pentagon := fun W X Y Z => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal k G ω hω).pentagon W.obj X.obj Y.obj Z.obj
    triangle := fun X Y => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal k G ω hω).triangle X.obj Y.obj }

/-- The twisted tensor product remains additive on degree-preserving maps. -/
theorem twistedMonoidalPreadditive :
    letI := twistedMonoidal k G ω hω
    MonoidalPreadditive (GradedVec k G) := by
  obtain ⟨left_zero, right_zero, left_add, right_add⟩ := monoidalPreadditive k G
  let _ := twistedMonoidal k G ω hω
  exact ⟨left_zero, right_zero, left_add, right_add⟩

/-- The twisted tensor product remains `k`-linear on degree-preserving maps. -/
theorem twistedMonoidalLinear :
    letI := twistedMonoidal k G ω hω
    letI := twistedMonoidalPreadditive k G ω hω
    MonoidalLinear k (GradedVec k G) := by
  obtain ⟨left_smul, right_smul⟩ := monoidalLinear k G
  let _ := twistedMonoidal k G ω hω
  let _ := twistedMonoidalPreadditive k G ω hω
  exact ⟨left_smul, right_smul⟩

end CatLib.GradedVec

/-! ## The pointed category and its fusion instance -/

namespace CatLib

universe u
variable {k G : Type u} [Field k] [Group G]

/-- EGNO's `Vec_G^ω` for a multiplicative three-cocycle `ω` on `G` with values
in `kˣ`. Its objects are finite-dimensional `G`-graded vector spaces over `k`.
The cocycle equation supplies the pentagon for the twisted associator. -/
def TwistedGradedVec (ω : G → G → G → kˣ) (_hω : IsAssociatorCocycle ω) := GradedVec k G

namespace TwistedGradedVec

variable (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)

instance : Category (TwistedGradedVec ω hω) := inferInstanceAs (Category (GradedVec k G))
instance : Abelian (TwistedGradedVec ω hω) := inferInstanceAs (Abelian (GradedVec k G))
instance : Linear k (TwistedGradedVec ω hω) := inferInstanceAs (Linear k (GradedVec k G))

/-- The associator acts by `ω(g,h,i)` on homogeneous tensors of degrees `g,h,i`. -/
instance monoidal : MonoidalCategory (TwistedGradedVec ω hω) := GradedVec.twistedMonoidal k G ω hω

instance : MonoidalPreadditive (TwistedGradedVec ω hω) := GradedVec.twistedMonoidalPreadditive k G ω hω

instance : MonoidalLinear k (TwistedGradedVec ω hω) := GradedVec.twistedMonoidalLinear k G ω hω

instance : LocallyFinite k (TwistedGradedVec ω hω) := GradedVec.locallyFinite k

/-- The twisted tensor unit is the one-dimensional space in degree one. -/
def lineUnitIso : (show TwistedGradedVec ω hω from GradedVec.line k (1 : G)) ≅ 𝟙_ (TwistedGradedVec ω hω) :=
  ObjectProperty.isoMk _ (Discrete.natIso fun i ↦ GradedVec.lineUnitComponent k i.as)

/-- Tensor products of homogeneous lines keep their degree formula under the twist. -/
def tensorLines (g h : G) :
    (show TwistedGradedVec ω hω from GradedVec.line k g) ⊗ GradedVec.line k h ≅
      GradedVec.line k (g * h) :=
  ObjectProperty.isoMk _ (Discrete.natIso fun i ↦ GradedVec.lineTensorComponent k g h i.as)

/-- Every simple object is tensor-invertible, since a degree-`g` line pairs
with the degree-`g⁻¹` line. Twisting leaves these tensor products intact. -/
theorem pointed : IsPointedTensorCategory (C := TwistedGradedVec ω hω) :=
  @GradedVec.simple_tensorInvertible k G _ _ (monoidal ω hω)
    (tensorLines ω hω)
    (lineUnitIso ω hω)

/-- EGNO 2.10.14. Extending duals of lines over finite biproducts gives both
left and right duals for every finite-dimensional twisted graded space. -/
instance rigid : RigidCategory (TwistedGradedVec ω hω) :=
  rigidOfSemisimpleInvertibles (D := TwistedGradedVec ω hω) (GradedVec.semisimple k) (pointed ω hω)

/-- A cocycle twist preserves scalar endomorphisms of the unit. -/
theorem unit_scalars : Function.Bijective (algebraMap k (End (𝟙_ (TwistedGradedVec ω hω)))) := by
  exact bijective_algebraMap_end_of_iso (C := TwistedGradedVec ω hω) (lineUnitIso ω hω)
    (GradedVec.line_scalars k (1 : G))

/-- EGNO 4.1.2. The twisted category is tensor over `k` for any grading group. -/
instance tensorCategory : IsTensorCategory k (TwistedGradedVec ω hω) where
  unit_scalars := unit_scalars ω hω

/-- EGNO 4.1.2. For finite `G`, every cocycle twist `Vec_G^ω` is fusion over `k`. -/
instance fusion [Finite G] : IsFusionCategory k (TwistedGradedVec ω hω) := by
  let : Finite (SimpleClass (TwistedGradedVec ω hω)) := GradedVec.finite_simpleClasses k
  exact IsFusionCategory.ofSemisimple k (TwistedGradedVec ω hω)
    (GradedVec.semisimple k) (unit_scalars ω hω)

end TwistedGradedVec

end CatLib
