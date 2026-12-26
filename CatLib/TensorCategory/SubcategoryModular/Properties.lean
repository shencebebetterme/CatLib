/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.SubcategoryModular.
-/
module
/-
Modular subcategories and the S-matrix of the ambient category.
-/
public import CatLib.TensorCategory.Pivotal.Ribbon.Properties
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory.Properties
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.FullSubcategory.Properties
public import CatLib.TensorCategory.SimpleClass.Properties
public import CatLib.TensorCategory.SubcategoryModular
public import CatLib.TensorCategory.ThickMonoidal.Properties
public import CatLib.TensorCategory.Modular.Properties
public import CatLib.TensorCategory.RestrictTwist

@[expose] public section
open CatLib
/-! # Modular subcategories and the S-matrix of the ambient category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] (θ : 𝟭 C ≅ 𝟭 C)

/-- The restriction of a twist to a full monoidal subcategory is a twist. -/
theorem isTwist_restrictTwist (hθ : IsTwist θ) : IsTwist (restrictTwist P θ) := by
  intro X Y
  ext
  exact hθ X.obj Y.obj

variable [RightRigidCategory C] (h : ∀ X : C, P X → P Xᘁ)

/-- The restriction of a ribbon structure to a full monoidal subcategory that contains the
right dual of each of its objects is a ribbon structure, for the duals of the ambient
category. -/
theorem isRibbon_restrictTwist (hθ : IsRibbon θ) :
    letI := P.rightRigidFullSubcategory h
    IsRibbon (restrictTwist P θ) := by
  refine ⟨isTwist_restrictTwist P θ hθ.1, fun X => ?_⟩
  ext
  exact hθ.2 X.obj

/-- The dimension of an object of a full monoidal subcategory with the duals of the ambient
category, for the restriction of `θ`, is its dimension in the ambient category. -/
theorem ribbonDim_restrictTwist_hom (X : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    (ribbonDim (restrictTwist P θ) X).hom = ribbonDim θ X.obj :=
  rfl

/-- The trace of the double braiding of two objects of a full monoidal subcategory with the
duals of the ambient category, for the restriction of `θ`, is the one of the ambient
category. -/
theorem sPairing_restrictTwist_hom (X Y : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    (sPairing (restrictTwist P θ) X Y).hom = sPairing θ X.obj Y.obj :=
  rfl

end Trace

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (P : ObjectProperty C)

/-- The scalar of an endomorphism in a full subcategory is the scalar of the underlying
endomorphism. -/
theorem endScalar_fullSubcategory {X : P.FullSubcategory} (f : X ⟶ X) :
    endScalar k f = endScalar k f.hom := by
  have h : ∀ a : k, a • 𝟙 X = f ↔ a • 𝟙 X.obj = f.hom := fun a =>
    ⟨fun h => congrArg InducedCategory.Hom.hom h, fun h => P.hom_ext h⟩
  have hiff : (∃! a : k, a • 𝟙 X = f) ↔ ∃! a : k, a • 𝟙 X.obj = f.hom := existsUnique_congr h
  unfold endScalar
  by_cases hf : ∃! a : k, a • 𝟙 X = f
  · rw [dite_eq_left hf, dite_eq_left (hiff.mp hf)]
    exact (hiff.mp hf).choose_spec.2 _ ((h _).mp hf.choose_spec.1)
  · rw [dite_eq_right hf, dite_eq_right (fun h' => hf (hiff.mpr h'))]

variable [P.IsStableUnderRetracts]

end Scalar

section Premodular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  (P : ObjectProperty C)

/-- The entry of the S-matrix of a full monoidal subcategory with the duals of the ambient
category, for the restriction of `θ`, at two classes of simple objects of the subcategory is
the entry of the S-matrix of the ambient category at any two classes with representatives
isomorphic to theirs. -/
theorem sMatrix_restrictTwist [P.IsMonoidal] (h : ∀ X : C, P X → P Xᘁ)
    (a b : SimpleClass P.FullSubcategory) (a' b' : SimpleClass C)
    (ea : a.rep.obj ≅ a'.rep) (eb : b.rep.obj ≅ b'.rep) :
    letI := P.rightRigidFullSubcategory h
    sMatrix k (restrictTwist P θ) a b = sMatrix k θ a' b' := by
  let _ := P.rightRigidFullSubcategory h
  change endScalar k (sPairing (restrictTwist P θ) a.rep b.rep) =
    endScalar k (sPairing θ a'.rep b'.rep)
  rw [endScalar_fullSubcategory, sPairing_restrictTwist_hom, sPairing_congr θ ea eb]

variable [IsThickMonoidal P]

/-- A fusion subcategory of a pre-modular category that contains the dual of each of its
objects is a pre-modular category, for the restriction of the ribbon structure. -/
theorem isPremodular_restrictTwist (h : ∀ X : C, P X → P Xᘁ) (hC : IsPremodular k θ) :
    letI := P.rightRigidFullSubcategory h
    IsPremodular k (restrictTwist P θ) := by
  let _ := P.rightRigidFullSubcategory h
  obtain ⟨hF, hθ⟩ := hC
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  exact ⟨SemisimpleAbelian.isFusion_fullSubcategory k P
    ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩, isRibbon_restrictTwist P θ h hθ⟩

/-- A fusion subcategory of a pre-modular category that contains the dual of each of its
objects is a modular category, for the restriction of the ribbon structure, if and only if
the block of the S-matrix of the ambient category on the classes of its simple objects is
invertible. -/
theorem isModular_restrictTwist_iff_isUnit_det [DecidableEq (SimpleClass C)]
    (h : ∀ X : C, P X → P Xᘁ) (hC : IsPremodular k θ) (K : Finset (SimpleClass C))
    (hK : ∀ a, a ∈ K ↔ P a.rep) :
    letI := P.rightRigidFullSubcategory h
    IsModular k (restrictTwist P θ) ↔
      IsUnit (Matrix.of fun a b : K => sMatrix k θ a b).det := by
  classical
  let _ := P.rightRigidFullSubcategory h
  have hpre := isPremodular_restrictTwist k θ P h hC
  have hF := hC.1
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k P
  let e' : SimpleClass P.FullSubcategory ≃ K := e.trans (Equiv.subtypeEquivRight hK).symm
  have hfin : Finite (SimpleClass P.FullSubcategory) := Finite.of_equiv K e'.symm
  let _ : Fintype (SimpleClass P.FullSubcategory) := Fintype.ofFinite _
  have hS : sMatrix k (restrictTwist P θ) =
      (Matrix.of fun a b : K => sMatrix k θ a b).submatrix e' e' := by
    ext a b
    exact sMatrix_restrictTwist k θ P h a b _ _ (he a).some (he b).some
  have hmod : IsModular k (restrictTwist P θ) ↔ IsUnit (sMatrix k (restrictTwist P θ)).det := by
    rw [isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero]
    exact ⟨fun h => h.2.2, fun h => ⟨hpre, hfin, h⟩⟩
  rw [hmod, hS, Matrix.det_submatrix_equiv_self]

end Premodular

end CatLib.TensorCategory
