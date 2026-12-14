module

public import CatLib.TensorCategory.Ribbon.AlcoveQuotient
public import CatLib.TensorCategory.Ribbon.MonodromyTrace

/-! # Ribbon fusion on an alcove quotient

The full subcategory of a dual-closed monoidal family inherits the
ambient cups, caps and twist. Projecting these to the trace quotient
identifies its Hopf links with those on the original representatives.
In particular no abelian structure on the family itself is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace FullRibbonSubcategory
variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal]

/-- Restrict the chosen cup and cap on `X.obj` and `Y.obj` without
changing the underlying maps. -/
@[instance_reducible] def pairing {X Y : P.FullSubcategory} (p : ExactPairing X.obj Y.obj) :
    ExactPairing X Y where
  coevaluation' := ObjectProperty.homMk p.coevaluation'
  evaluation' := ObjectProperty.homMk p.evaluation'
  coevaluation_evaluation' := P.ι.map_injective p.coevaluation_evaluation'
  evaluation_coevaluation' := P.ι.map_injective p.evaluation_coevaluation'

variable [RigidCategory C]
  (hd : ∀ {X : C}, P X → P (ᘁX) ∧ P Xᘁ)

/-- Dual closure gives the rigid structure with `(Xᘁ).obj = X.objᘁ` and
`(ᘁX).obj = ᘁX.obj`. -/
@[instance_reducible] def rigid : RigidCategory P.FullSubcategory where
  rightDual X := {
    rightDual := ⟨X.objᘁ, (hd X.property).2⟩
    exact := pairing P (RightRigidCategory.rightDual X.obj).exact }
  leftDual X := {
    leftDual := ⟨ᘁX.obj, (hd X.property).1⟩
    exact := pairing P (LeftRigidCategory.leftDual X.obj).exact }

variable [BraidedCategory C] (r : RibbonStructure C)

/-- The twist on the subcategory is the ambient one, `(θ X).hom = θ X.obj`. -/
def ribbon : letI := rigid P hd; RibbonStructure P.FullSubcategory := by
  letI := rigid P hd
  exact {
    θ := NatIso.ofComponents (fun X => P.isoMk (r.θ.app X.obj)) (by
      intro X Y f
      exact P.ι.map_injective (r.θ.hom.naturality f.hom))
    tensor := fun X Y => P.ι.map_injective (r.tensor X.obj Y.obj)
    ribbon := fun X => P.ι.map_injective (r.ribbon X.obj) }

/-- Restriction preserves the ambient trace of every endomorphism. -/
theorem trace {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := rigid P hd
    ((ribbon P hd r).trace f).asHom.hom = (r.trace f.hom).asHom := rfl

end FullRibbonSubcategory

namespace AlcoveData
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C} (d : AlcoveData r Λ)
  [HasFiniteBiproducts d.family.FullSubcategory] [d.family.IsMonoidal]
  [Finite (Subtype d.inside)] (h : d.Labels)
  (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)

local notation "t" => r.toBraidingTwist.toPivotal.cyclicTrace ℂ

/-- BK 3.3.19. The ribbon on the quotient has the original twist, braiding
and duality maps projected modulo the radical of the ambient trace. -/
@[instance_reducible] def ribbonFusion : RibbonFusionCategory ℂ d.Quotient := by
  letI := FullRibbonSubcategory.rigid d.family hd
  letI := d.fusion h
  letI := BraidedFusionCategory.ofExisting ℂ d.Quotient
  exact PremodularCategory.ofRibbon ℂ
    (TensorStable.projectRibbon ((t).restrict d.family).relation
      (FullRibbonSubcategory.ribbon d.family hd r))

/-- On a projected alcove line the twist has the same scalar as on
the original highest-weight module. -/
theorem twist_line (i : Subtype d.inside) (a : ℂ)
    (twist : r.θ.hom.app (d.T i) = a • 𝟙 (d.T i)) :
    letI := d.ribbonFusion h hd
    (RibbonCategory.ribbon (C := d.Quotient)).θ.hom.app (d.line h i) =
      a • 𝟙 (d.line h i) := by
  let := d.ribbonFusion h hd
  apply ((t).quotientInclusion d.family).map_injective
  exact congrArg (t).project.map twist

/-- The quotient and ambient ribbon dimensions of an alcove module agree,
using the scalar action on each tensor unit. -/
theorem trace_line_iff (i : Subtype d.inside) (a : ℂ) :
    letI := d.ribbonFusion h hd
    ((RibbonCategory.ribbon (C := d.Quotient)).trace (𝟙 (d.line h i))).asHom =
      a • 𝟙 (𝟙_ d.Quotient) ↔ (r.trace (𝟙 (d.T i))).asHom = a • 𝟙 (𝟙_ C) := by
  let := d.ribbonFusion h hd
  rw [← ((t).quotientInclusion d.family).map_injective.eq_iff]
  exact (r.project_unit_bijective ℂ).injective.eq_iff

/-- An ambient Hopf-link calculation with a common scale `a` identifies
the rescaled categorical S-matrix on the open alcove. -/
theorem smul_sMatrix_eq (a : ℂ) (M : Matrix (Subtype d.inside) (Subtype d.inside) ℂ)
    (trace : ∀ i j : Subtype d.inside,
      a • (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom = M i j • 𝟙 (𝟙_ C)) :
    letI := d.ribbonFusion h hd
    a • ((RibbonCategory.ribbon (C := d.Quotient)).sMatrix ℂ).submatrix
      (d.simpleEquiv h) (d.simpleEquiv h) = M := by
  let := d.ribbonFusion h hd
  let R := RibbonCategory.ribbon (C := d.Quotient)
  ext i j
  let E := TensorCategory.unitEndEquiv (C := d.Quotient) (k := ℂ)
  change a • E.symm (R.trace (doubleBraiding (d.simpleEquiv h i).rep
    (d.simpleEquiv h j).rep).hom) = M i j
  rw [← map_smul, E.symm_apply_eq]
  apply End.ext
  change a • (R.trace (doubleBraiding (d.simpleEquiv h i).rep (d.simpleEquiv h j).rep).hom).asHom =
    M i j • 𝟙 (𝟙_ d.Quotient)
  rw [R.trace_doubleBraiding_iso (d.repIso h i) (d.repIso h j)]
  apply ((t).quotientInclusion d.family).map_injective
  exact congrArg (t).project.map (trace i j)

/-- A scalar Hopf-link identity on the ambient indecomposables gives the
unnormalized categorical S-matrix in the order of the open alcove. -/
theorem sMatrix_eq (M : Matrix (Subtype d.inside) (Subtype d.inside) ℂ)
    (trace : ∀ i j : Subtype d.inside,
      (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom = M i j • 𝟙 (𝟙_ C)) :
    letI := d.ribbonFusion h hd
    ((RibbonCategory.ribbon (C := d.Quotient)).sMatrix ℂ).submatrix
      (d.simpleEquiv h) (d.simpleEquiv h) = M := by
  simpa only [one_smul] using d.smul_sMatrix_eq h hd 1 M (by simpa only [one_smul] using trace)

end AlcoveData
end CatLib
end
