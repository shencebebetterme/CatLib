/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:10:50 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableTriangles
public import Mathlib.CategoryTheory.Shift.Induced
public import Mathlib.CategoryTheory.Shift.Adjunction

/-! # Transport of distinguished triangles along an equivalence

Transport the shift and distinguished triangles through an equivalence.
When the original category has a separable triangle functor, the transported
triangles are detected by the corresponding functor on the target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Pretriangulated
open CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D]

/-- Pull back the distinguished triangles along a shift-compatible
equivalence `L : D ⥤ C`. Lift the cone vertex by essential surjectivity. -/
@[instance_reducible] def pretriangulatedOfEquivalence [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive]
    (L : D ⥤ C) [L.IsEquivalence] [L.CommShift ℤ] [L.Additive] :
    Pretriangulated D where
  distinguishedTriangles := L.mapTriangle.obj ⁻¹' (distTriang C)
  isomorphic_distinguished _ h _ e :=
    isomorphic_distinguished _ h _ (L.mapTriangle.mapIso e)
  contractible_distinguished X :=
    isomorphic_distinguished _ (contractible_distinguished (L.obj X)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) L.mapZeroObject)
  distinguished_cocone_triangle {X Y} f := by
    obtain ⟨Z, g, h, mem⟩ := distinguished_cocone_triangle (L.map f)
    let e := L.objObjPreimageIso Z
    refine ⟨L.objPreimage Z, L.preimage (g ≫ e.inv),
      L.preimage (e.hom ≫ h ≫ (L.commShiftIso (1 : ℤ)).inv.app X),
      isomorphic_distinguished _ mem _ ?_⟩
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e
  rotate_distinguished_triangle T :=
    (rotate_distinguished_triangle (L.mapTriangle.obj T)).trans
      (distinguished_iff_of_iso (L.mapTriangleRotateIso.app T))
  complete_distinguished_triangle_morphism T U hT hU a b comm := by
    obtain ⟨c, hc, hd⟩ := complete_distinguished_triangle_morphism
      (L.mapTriangle.obj T) (L.mapTriangle.obj U) hT hU (L.map a) (L.map b)
      (by simpa using L.congr_map comm)
    refine ⟨L.preimage c, L.map_injective ?_, L.map_injective ?_⟩
    · simpa using hc
    · rw [← cancel_mono ((L.commShiftIso (1 : ℤ)).hom.app U.obj₁)]
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc,
        CategoryTheory.Functor.commShiftIso_hom_naturality,
        CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.mapTriangle_obj,
        Triangle.mk_mor₃] using hd

variable [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- A triangle equivalence `K` with triangles in the target detected by
`U`. All target structures are local to this choice of equivalence. -/
structure TriangleComparison (K : C ⥤ D) (U : D ⥤ B) where
  equivalence : K.IsEquivalence
  [zero : HasZeroObject D]
  [shift : HasShift D ℤ]
  [additive : ∀ n : ℤ, (shiftFunctor D n).Additive]
  [triangles : Pretriangulated D]
  [comparisonShift : K.CommShift ℤ]
  [forgetShift : U.CommShift ℤ]
  exactComparison : K.IsTriangulated
  octahedral : IsTriangulated C → IsTriangulated D
  detects (T : Triangle D) : U.mapTriangle.obj T ∈ distTriang B ↔ T ∈ distTriang D

/-- Transfer the shift by `L ⋙ shiftFunctor C n ⋙ K`, where `L` is
inverse to `K`. A separable triangle functor `G ≅ K ⋙ U` detects
distinguished triangles after transport. -/
def triangleComparisonOfEquivalence (e : C ≌ D) [e.functor.Additive]
    {G : C ⥤ B} [G.CommShift ℤ] [G.IsTriangulated] (s : FunctorSeparation G)
    (U : D ⥤ B) (α : G ≅ e.functor ⋙ U) : TriangleComparison e.functor U := by
  let shift (n : ℤ) := e.inverse ⋙ shiftFunctor C n ⋙ e.functor
  let i (n : ℤ) : e.functor ⋙ shift n ≅ shiftFunctor C n ⋙ e.functor :=
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight e.unitIso.symm _ ≪≫ (shiftFunctor C n ⋙ e.functor).leftUnitor
  letI := HasShift.induced e.functor ℤ shift i
  letI := CategoryTheory.Functor.CommShift.ofInduced e.functor ℤ shift i
  letI := e.commShiftInverse ℤ
  have : e.CommShift ℤ := e.commShift_of_functor ℤ
  have : HasZeroObject D := e.functor.hasZeroObject_of_additive
  have : ∀ n : ℤ, (shiftFunctor D n).Additive := by
    intro n
    change (e.inverse ⋙ shiftFunctor C n ⋙ e.functor).Additive
    infer_instance
  letI := pretriangulatedOfEquivalence e.inverse
  have : e.inverse.IsTriangulated := ⟨fun _ ht => ht⟩
  have : e.functor.IsTriangulated :=
    (CategoryTheory.Functor.isTriangulated_iff_comp_right e.unitIso.symm).mpr inferInstance
  let β : e.inverse ⋙ G ≅ U := isoWhiskerLeft _ α ≪≫
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight e.counitIso _ ≪≫ U.leftUnitor
  letI := CategoryTheory.Functor.CommShift.ofIso β ℤ
  have : NatTrans.CommShift β.hom ℤ := CategoryTheory.Functor.CommShift.ofIso_compatibility β ℤ
  refine { equivalence := inferInstance, exactComparison := inferInstance,
           octahedral := fun _ => IsTriangulated.of_fully_faithful_triangulated_functor e.inverse,
           detects := ?_ }
  intro T
  rw [← distinguished_iff_of_iso ((CategoryTheory.Functor.mapTriangleIso β).app T),
    distinguished_iff_of_iso ((CategoryTheory.Functor.mapTriangleCompIso e.inverse G).app T)]
  exact s.map_distinguished_iff (e.inverse.mapTriangle.obj T)

end CatLib
