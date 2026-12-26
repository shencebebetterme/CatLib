/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balancing
public import CatLib.TensorCategory.Ribbon
public import CatLib.TensorCategory.PivotalOfDuals
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Centralizer
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import CatLib.Modular.Vafa
public import CatLib.TensorCategory.CenterOfBraided
public import CatLib.TensorCategory.Equivalence.Simples
public import CatLib.TensorCategory.SimpleClassSum
public import CatLib.TensorCategory.SubcategoryLift
public import CatLib.TensorCategory.SubcategoryModular
public import CatLib.TensorCategory.Center.Fusion
public import CatLib.TensorCategory.Center.Fusion.Rigid
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
/-! # The Drinfeld centre of a modular category as a product -/


namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory CategoryTheory.Limits

universe w v v₁ v₂ u u₁ u₂

/-! ### The essential image of a monoidal functor -/

section EssImage

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The essential image of a monoidal functor contains the unit object and is closed under
tensor products. -/
theorem isMonoidal_essImage : F.essImage.IsMonoidal where
  prop_unit := ⟨𝟙_ C, ⟨(Functor.Monoidal.εIso F).symm⟩⟩
  prop_tensor := fun _ _ hX hY =>
    ⟨hX.witness ⊗ hY.witness,
      ⟨(Functor.Monoidal.μIso F _ _).symm ≪≫ (hX.getIso ⊗ᵢ hY.getIso)⟩⟩

end EssImage

section EssImageAdditive

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- The essential image of a fully faithful functor from an idempotent complete category is
closed under retracts. -/
theorem isStableUnderRetracts_essImage [F.Full] [F.Faithful] [IsIdempotentComplete C] :
    F.essImage.IsStableUnderRetracts where
  of_retract := by
    rintro W' W r ⟨X, ⟨e⟩⟩
    obtain ⟨q, hq⟩ := F.map_surjective (e.hom ≫ r.r ≫ r.i ≫ e.inv)
    have hqq : q ≫ q = q := by
      apply F.map_injective
      rw [F.map_comp, hq]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, r.retract_assoc]
    obtain ⟨Y, j, s, hjs, hsj⟩ := IsIdempotentComplete.idempotents_split X q hqq
    refine ⟨Y, ⟨⟨F.map j ≫ e.hom ≫ r.r, r.i ≫ e.inv ≫ F.map s, ?_, ?_⟩⟩⟩
    · have h1 : e.hom ≫ r.r ≫ r.i ≫ e.inv ≫ F.map s = F.map (s ≫ j) ≫ F.map s := by
        rw [hsj, hq]
        simp only [Category.assoc]
      simp only [Category.assoc]
      rw [h1, ← F.map_comp, ← F.map_comp, ← Category.assoc, ← Category.assoc, hjs,
        Category.id_comp, hjs, F.map_id]
    · have h1 : F.map s ≫ F.map j = e.hom ≫ r.r ≫ r.i ≫ e.inv := by
        rw [← F.map_comp, hsj, hq]
      simp only [Category.assoc]
      rw [reassoc_of% h1]
      simp [r.retract]

variable [Preadditive C] [Preadditive D] [F.Additive]

/-- The essential image of an additive functor from a category with binary direct sums contains
every direct sum of two of its members. -/
theorem essImage_biprod [HasBinaryBiproducts C] {W₁ W₂ : D} (b : BinaryBicone W₁ W₂)
    (hb : b.IsBilimit) (h₁ : F.essImage W₁) (h₂ : F.essImage W₂) : F.essImage b.pt := by
  obtain ⟨X₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨X₂, ⟨e₂⟩⟩ := h₂
  refine ⟨X₁ ⊞ X₂, ⟨⟨F.map biprod.fst ≫ e₁.hom ≫ b.inl + F.map biprod.snd ≫ e₂.hom ≫ b.inr,
    b.fst ≫ e₁.inv ≫ F.map biprod.inl + b.snd ≫ e₂.inv ≫ F.map biprod.inr, ?_, ?_⟩⟩⟩
  · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, b.inl_fst_assoc,
      b.inl_snd_assoc, b.inr_fst_assoc, b.inr_snd_assoc, zero_comp, comp_zero, add_zero, zero_add,
      Iso.hom_inv_id_assoc]
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have h11 : F.map (biprod.inl : X₁ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.fst = 𝟙 _ := by
      rw [← F.map_comp, biprod.inl_fst, F.map_id]
    have h12 : F.map (biprod.inl : X₁ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.snd = 0 := by
      rw [← F.map_comp, biprod.inl_snd, F.map_zero]
    have h21 : F.map (biprod.inr : X₂ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.fst = 0 := by
      rw [← F.map_comp, biprod.inr_fst, F.map_zero]
    have h22 : F.map (biprod.inr : X₂ ⟶ X₁ ⊞ X₂) ≫ F.map biprod.snd = 𝟙 _ := by
      rw [← F.map_comp, biprod.inr_snd, F.map_id]
    rw [reassoc_of% h11, reassoc_of% h12, reassoc_of% h21, reassoc_of% h22]
    simp only [zero_comp, comp_zero, add_zero, zero_add, Iso.inv_hom_id_assoc]
    exact IsBilimit.binary_total hb

/-- The essential image of a fully faithful additive monoidal functor from an idempotent
complete category with binary direct sums is a fusion subcategory. -/
theorem isThickMonoidal_essImage [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]
    [F.Full] [F.Faithful] [IsIdempotentComplete C] [HasBinaryBiproducts C] :
    IsThickMonoidal F.essImage :=
  { isMonoidal_essImage F, isStableUnderRetracts_essImage F with
    prop_biprod := fun b hb h₁ h₂ => essImage_biprod F b hb h₁ h₂ }

end EssImageAdditive

namespace Center
open CategoryTheory.Center

/-! ### The two embeddings and their images -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object `Y` of the Drinfeld centre centralizes the image of `X` under `Center.ofBraided C` if and
only if its half-braiding at `X` is the inverse of the braiding of `X` with `Y`. -/
theorem centralize_obj_ofBraided_iff (Y : Center C) (X : C) :
    Centralizes Y ((Center.ofBraided C).obj X) ↔
      (Y.2.β X).hom = (β_ X ((Center.forget C).obj Y)).inv := by
  have key : (Center.forget C).map ((β_ Y ((Center.ofBraided C).obj X)).hom ≫ (β_ ((Center.ofBraided C).obj X) Y).hom)
      = (Y.2.β X).hom ≫ (β_ X ((Center.forget C).obj Y)).hom := rfl
  simp only [Centralizes, doubleBraiding, Iso.trans_hom]
  constructor
  · intro h
    rw [h] at key
    exact (Iso.comp_hom_eq_id _).mp key.symm
  · intro h
    apply (Center.forget _).map_injective
    rw [key]
    exact (Iso.comp_hom_eq_id _).mpr h

/-- An object of the Drinfeld centre centralizes the essential image of `Center.ofBraided C` if and only
if its half-braiding is the inverse braiding. -/
theorem centralizer_essImage_ofBraided_iff (Y : Center C) :
    braidedCentralizer (Center.ofBraided C).essImage Y ↔
      ∀ U : C, (Y.2.β U).hom = (β_ U ((Center.forget C).obj Y)).inv := by
  constructor
  · intro h U
    exact (centralize_obj_ofBraided_iff Y U).mp (h _ ((Center.ofBraided C).obj_mem_essImage U))
  · intro h W hW
    exact Centralizes.of_iso_right hW.getIso ((centralize_obj_ofBraided_iff Y _).mpr (h _))

end Braided

section Functors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The functor `Center.ofBraided C` is faithful. -/
theorem faithful_ofBraided : (Center.ofBraided C).Faithful :=
  CatLib.TensorCategory.faithful_ofBraided

/-- The functor `Center.ofBraided C` is full. -/
theorem full_ofBraided : (Center.ofBraided C).Full :=
  CatLib.TensorCategory.full_ofBraided

variable [Preadditive C] [MonoidalPreadditive C]

/-- The functor `Center.ofBraided C` is additive. -/
theorem additive_ofBraided : (Center.ofBraided C).Additive where
  map_add {_ _ f g} :=
    (Center.forget _).map_injective (forget_map_add ((Center.ofBraided C).map f) ((Center.ofBraided C).map g)).symm

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The functor `Center.ofBraided C` is linear. -/
theorem linear_ofBraided :
    have := additive_ofBraided (C := C)
    (Center.ofBraided C).Linear k :=
  have := additive_ofBraided (C := C)
  { map_smul := fun f r => (Center.forget _).map_injective (forget_map_smul k r ((Center.ofBraided C).map f)).symm }

end Functors

end Center

end CatLib.TensorCategory
