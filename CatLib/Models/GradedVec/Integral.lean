/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:49:56 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Twisted graded finite free modules over a commutative ring

For a finite group `G` the component of a tensor product in degree `g`
is the direct sum of `Xₐ ⊗[R] Yᵦ` over `a*b = g`. In particular it is
finite free if the factors are. A unit-valued cocycle gives the
associator over `R` itself, before passage to any residue field.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory Limits MonoidalCategory
open scoped Classical TensorProduct
universe u
variable (R G : Type u) [CommRing R] [Group G]
attribute [local instance] diagramConvolution

/-- Finite freeness is imposed on each homogeneous component `X_g`. -/
def finiteFree : ObjectProperty (Discrete G ⥤ ModuleCat.{u} R) :=
  fun X => ∀ g : G, Module.Finite R (X.obj ⟨g⟩) ∧ Module.Free R (X.obj ⟨g⟩)

/-- The degree-`g` component as an actual direct sum of tensor products. -/
def convolutionComponent (X Y : Discrete G ⥤ ModuleCat.{u} R) (g : G) :
    (X ⊗ Y).obj ⟨g⟩ ≅ ModuleCat.of R
      (DirectSum {ab : G × G // ab.1 * ab.2 = g} fun i => X.obj ⟨i.val.1⟩ ⊗[R] Y.obj ⟨i.val.2⟩) :=
  ModuleCat.coprodIsoDirectSum (fun i : {ab : G × G // ab.1 * ab.2 = g} =>
    X.obj ⟨i.val.1⟩ ⊗ Y.obj ⟨i.val.2⟩)

variable [Finite G]

/-- The finite free diagrams are closed under the tensor unit and convolution. -/
theorem finiteFree_isMonoidal : (finiteFree R G).IsMonoidal where
  prop_unit g := by
    by_cases h : g = 1
    · subst g
      let e := (convolutionUnitAtOne R G).toLinearEquiv.symm
      exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
    · have := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero R G g h)
      exact ⟨inferInstance, inferInstance⟩
  prop_tensor X Y hX hY g := by
    let (a : G) : Module.Finite R (X.obj ⟨a⟩) := (hX a).1
    let (a : G) : Module.Free R (X.obj ⟨a⟩) := (hX a).2
    let (a : G) : Module.Finite R (Y.obj ⟨a⟩) := (hY a).1
    let (a : G) : Module.Free R (Y.obj ⟨a⟩) := (hY a).2
    let e := (convolutionComponent R G X Y g).toLinearEquiv.symm
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

attribute [local instance] finiteFree_isMonoidal

/-- Restrict the cocycle-twisted convolution to graded finite free modules,
with `α(xₐ ⊗ yᵦ ⊗ z_c) = ω(a,b,c) • (xₐ ⊗ (yᵦ ⊗ z_c))`. -/
@[instance_reducible] def twistedFiniteFreeMonoidal
    (ω : G → G → G → Rˣ) (h : IsAssociatorCocycle ω) :
    MonoidalCategory (finiteFree R G).FullSubcategory :=
  { @ObjectProperty.fullMonoidalSubcategory _ _ (diagramConvolution R G) _ (finiteFree_isMonoidal R G) with
    associator := fun X Y Z => ObjectProperty.isoMk (finiteFree R G) (twistAssociator ω X.obj Y.obj Z.obj)
    leftUnitor := fun X => ObjectProperty.isoMk (finiteFree R G) (twistLeftUnitor ω X.obj)
    rightUnitor := fun X => ObjectProperty.isoMk (finiteFree R G) (twistRightUnitor ω X.obj)
    associator_naturality := fun f g j => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal R G ω h).associator_naturality f.hom g.hom j.hom
    leftUnitor_naturality := fun f => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal R G ω h).leftUnitor_naturality f.hom
    rightUnitor_naturality := fun f => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal R G ω h).rightUnitor_naturality f.hom
    pentagon := fun W X Y Z => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal R G ω h).pentagon W.obj X.obj Y.obj Z.obj
    triangle := fun X Y => ObjectProperty.hom_ext _ <|
      (twistedDiagramMonoidal R G ω h).triangle X.obj Y.obj }

end CatLib.GradedVec
