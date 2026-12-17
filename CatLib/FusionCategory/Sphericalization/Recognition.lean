/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:16:14 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.TransportPivot
public import CatLib.FusionCategory.Sphericalization.MarkedGrading
public import CatLib.TensorCategory.Sphericalization.SphericalUnit
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence

/-! # Recognizing the sphericalization along a quotient

If a strong linear functor from a spherical category takes simples to
simples, it lifts canonically to the sphericalization. The underlying
isomorphism and the dimension determine an isomorphism of simple lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open Functor.LaxMonoidal Functor.Monoidal
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {T E : Type*} [Category* T] [Category* E] [FusionCategory ℂ T] [FusionCategory ℂ E]
  [Fintype (SimpleClass E)]

/-- An isomorphism between simple underlying objects lifts if dimensions agree. -/
theorem intertwines_of_dimension {A B : Cover E} [Simple B.obj] (e : A.obj ≅ B.obj)
    (h : pivotalDimension ℂ (coverPivotal E) A = pivotalDimension ℂ (coverPivotal E) B) :
    e.hom ≫ B.lift.1.hom = A.lift.1.hom ≫ (doubleDual E).map e.hom := by
  rw [coverPivotal_dimension, coverPivotal_dimension] at h
  have eq := B.lift.eq_of_dimension_eq (A.lift.transport e)
    ((A.lift.dimension_transport e).trans h)
  exact (congrArg (fun s => e.hom ≫ s) (congrArg (fun t => t.1.hom) eq.symm)).trans
    (A.lift.transport_intertwines e)

variable (F : T ⥤ E) [F.Monoidal] [F.Additive] [F.Linear ℂ] (p : PivotalStructure T)
  (hs : p.IsSpherical) (simpF : ∀ X : T, Simple X → Simple (F.obj X))

/-- The functor lifting the comparisons obtained by transporting the pivot. -/
def recognize : T ⥤ Cover E where
  obj X := ⟨F.obj X, transportPivot F p X, transportPivot_normalized F p hs simpF X⟩
  map f := ⟨F.map f, transportPivot_natural F p f⟩
  map_id X := Subtype.ext (F.map_id X)
  map_comp f g := Subtype.ext (F.map_comp f g)

local notation "L" => recognize F p hs simpF

instance : (L).Additive where map_add := by intros; exact Subtype.ext F.map_add
instance : (L).Linear ℂ where map_smul := by intros; exact Subtype.ext (F.map_smul _ _)

theorem recognize_dim (X : T) :
    pivotalDimension ℂ (coverPivotal E) ((L).obj X) = pivotalDimension ℂ p X := by
  rw [coverPivotal_dimension]
  exact transportPivot_dimension F p X

/-- The lifted functor is strong monoidal over the original functor. -/
instance recognizeMonoidal : (L).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := SphericalCover.isoMk (εIso F) (by
    let : Simple (𝟙_ T) := FusionCategory.simpleUnit ℂ
    let : Simple ((L).obj (𝟙_ T)).obj := simpF _ inferInstance
    refine intertwines_of_dimension (A := 𝟙_ (Cover E)) (B := (L).obj (𝟙_ T)) (εIso F) ?_
    rw [recognize_dim, pivotalDimension_unit, pivotalDimension_unit])
  μIso := fun X Y => SphericalCover.isoMk (μIso F X Y)
    ((transportPivot_tensor F p X Y).trans (Category.assoc _ _ _).symm)
  μIso_hom_natural_left := fun f X => Subtype.ext (μ_natural_left F f X)
  μIso_hom_natural_right := fun X f => Subtype.ext (μ_natural_right F X f)
  associativity := fun X Y Z => Subtype.ext (Functor.LaxMonoidal.associativity F X Y Z)
  left_unitality := fun X => Subtype.ext (Functor.LaxMonoidal.left_unitality F X)
  right_unitality := fun X => Subtype.ext (Functor.LaxMonoidal.right_unitality F X) }

theorem recognize_simple (X : T) [Simple X] : Simple ((L).obj X) := by
  let f := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := E)))
  exact @Functor.simple_of_simple_obj _ _ _ _ _ _ f _ _ _ _ _ (simpF X inferInstance)

/-- The lift of a negative-dimensional object sent to the unit is the sign. -/
def recognize_sign (b : T) (neg : pivotalDimension ℂ p b = -1) (e : F.obj b ≅ 𝟙_ E) :
    (L).obj b ≅ signObject E := by
  let : Simple (signObject E).obj := FusionCategory.simpleUnit ℂ
  refine SphericalCover.isoMk e (intertwines_of_dimension (A := (L).obj b) (B := signObject E) e ?_)
  rw [recognize_dim, neg, signObject_dimension]

/-- The lift preserves the specified pivots, using the canonical comparison
of the two double duals of its image. -/
theorem recognize_pivotal (X : T) :
    (L).map (p.iso.hom.app X) ≫ (Frobenius.PivotalTransport.doubleComparison (L) X).hom =
      (coverPivotal E).iso.hom.app ((L).obj X) := by
  refine (Frobenius.PivotalTransport.push_ofLift (L) (X := X) (p.iso.app X)).symm.trans ?_
  change (transportPivot (L) p X).hom = _
  apply Semisimple.map_ext_simple (L) (IsMultifusionCategory.semisimple ℂ X)
  intro i f
  let := recognize_simple F p hs simpF i.rep
  have eq : (transportPivot (L) p i.rep).hom = (coverPivotal E).iso.hom.app ((L).obj i.rep) :=
    lift_eq_of_trace_eq (transportPivot (L) p i.rep) ((coverPivotal E).iso.app _)
      ((transportPivot_dimension (L) p i.rep).trans (recognize_dim F p hs simpF i.rep).symm)
  rw [transportPivot_natural, eq]
  exact ((coverPivotal E).iso.hom.naturality _).symm

end CatLib.BalancedCover
