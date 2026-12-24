/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:43:37 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.BoundedShift
public import CatLib.CategoryTheory.DerivedOrbitCofan
public import CatLib.CategoryTheory.SeparableFactor

/-! # Chen, Proposition 4.5

For a coherent action of a finite group of invertible order, the
comparison `Dᵇ(Cᴳ) ⥤ Dᵇ(C)ᴳ` is a triangle equivalence. Derive the
coproduct presentation of induction and use it to identify the free
objects. The two separability arguments are distinct. The source uses
the derived section of the counit, and the target uses averaging in
the bounded derived category itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory Category Limits CategoricalGroupAction DerivedCategory FunctorSeparation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] boundedAction Abelian.hasFiniteBiproducts
attribute [local instance] EquivariantObject.hasShift forgetCommShift
attribute [local instance] boundedInductionIsLeftAdjoint boundedInductionIsRightAdjoint

universe w w'
variable (G C : Type*) [Group G] [Category* C] [CategoricalGroupAction G C] [Abelian C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} (EquivariantObject G C)]

section
variable [Finite G]

/-- Each translate of the induction unit is the corresponding biproduct
inclusion. Thus they exhibit the orbit coproduct. -/
def inductionCofanColimit (X : C) : IsColimit (Cofan.mk ((induction G C).obj X).obj
    (f := fun g : G => (act C g).obj X)
    (fun g => (act C g).map ((inductionAdjunction G C).unit.app X) ≫
      (forgetActionIso G C g).hom.app ((induction G C).obj X))) := by
  have e : (inductionAdjunction G C).unit.app X = inductionι G X := by
    change inductionι G X ≫ 𝟙 _ = _
    exact comp_id _
  refine IsColimit.ofIsoColimit (biproduct.isColimit (orbit G X)) (Cofan.ext (Iso.refl _) ?_)
  intro g
  change biproduct.ι (orbit G X) g ≫ 𝟙 _ =
    (act C g).map ((inductionAdjunction G C).unit.app X) ≫ (inductionAction X g).hom
  rw [comp_id, e]
  exact (map_inductionι X g).symm

/-- The translates of the derived unit still give a coproduct in `Dᵇ(C)`. -/
def boundedOrbitColimit (X : Bounded C) : IsColimit (boundedOrbitCofan G C X) :=
  isColimitOfReflects Bounded.ι ((Cofan.isColimitMapCoconeEquiv Bounded.ι _
    (boundedOrbitCofan G C X)).symm
      (DerivedCoherence.derivedCofanColimit (inductionAdjunction G C) (act C)
        (forgetActionIso G C) (inductionCofanColimit G C) X.obj))

/-- The comparison takes the derived induction of `X` to the free
equivariant object on `X`. The unit is the unit of the derived adjunction. -/
theorem bounded_induction_free (X : Bounded C) (Y : EquivariantObject G (Bounded C)) :
    Function.Bijective (fun f : (boundedEquivariantComparison G C).obj
      ((BoundedDerived.map (induction G C)).obj X) ⟶ Y =>
        (boundedInductionAdjunction G C).unit.app X ≫ f.hom) :=
  orbitFree (V := (boundedEquivariantComparison G C).obj
    ((BoundedDerived.map (induction G C)).obj X)) _ (boundedOrbitColimit G C X) Y

end

variable [Fintype G]
  (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))
include div

/-- The comparison is an equivalence. No splitting hypothesis on the
unbounded categories is involved. -/
theorem bounded_equivariant_equivalence : (boundedEquivariantComparison G C).IsEquivalence :=
  factor_equivalence _ (forget G (Bounded C)) (boundedInductionAdjunction G C)
    (BoundedDerived.separation (inductionAdjunction G C) (forgetSeparation G C div))
    (forgetSeparation G (Bounded C) (bounded_bijective_nsmul _ div))
    (bounded_induction_free G C)

/-- Chen, Proposition 4.5, for coherent actions. The comparison to
equivariant objects of the bounded derived category is a triangle
equivalence, with distinguished triangles detected by forgetting. -/
def boundedEquivariantTriangleComparison :
    TriangleComparison (boundedEquivariantComparison G C) (forget G (Bounded C)) := by
  letI := pretriangulated G (Bounded C) (bounded_bijective_nsmul _ div)
  have eq := bounded_equivariant_equivalence G C div
  have tri := boundedComparison_exact G C div
  refine { equivalence := eq, exactComparison := tri, detects := fun _ => Iff.rfl,
           octahedral := fun _ => ?_ }
  let E := (boundedEquivariantComparison G C).asEquivalence
  let : E.functor.CommShift ℤ := boundedComparisonCommShift G C
  have : E.functor.IsTriangulated := tri
  let := E.commShiftInverse ℤ
  have : E.CommShift ℤ := E.commShift_of_functor ℤ
  have : E.inverse.IsTriangulated :=
    (CategoryTheory.Functor.isTriangulated_iff_comp_right E.counitIso).mpr inferInstance
  exact IsTriangulated.of_fully_faithful_triangulated_functor E.inverse

end CatLib.EquivariantObject
