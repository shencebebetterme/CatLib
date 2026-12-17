/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:02:09 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldRigidity
public import CatLib.CategoryTheory.Semisimple.FramedBaseChange

/-!
# Multifusion categories over number fields (EGNO 9.1.8)

The category of frames is split multifusion over the number field.
Extending each Hom space to the ambient field gives the category with
the same framed objects and all ambient maps. Forgetting frames is then
an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Semisimple
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] (K : IntermediateField ℚ k)

/-- Recognition of scalar extension for a split semisimple form. Every
object is obtained up to isomorphism and the natural linear map on each
extended Hom space is an isomorphism. -/
structure IsScalarExtension {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear K A] [Linear k B] (J : A ⥤ B) : Prop where
  essSurj : J.EssSurj
  map_smul {X Y : A} (a : K) (f : X ⟶ Y) : J.map (a • f) = (a : k) • J.map f
  hom (X Y : A) :
    ∃ e : (k ⊗[K] (X ⟶ Y)) ≃ₗ[k] (J.obj X ⟶ J.obj Y), ∀ f, e (1 ⊗ₜ[K] f) = J.map f

variable {K}

/-- The category obtained after Hom-wise scalar extension is equivalent
to the original category by the identity on underlying objects. -/
def IsScalarExtension.equivalence {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear K A] [Linear k B] {J : A ⥤ B}
    (h : IsScalarExtension K J) : InducedCategory B J.obj ≌ B := by
  letI : (inducedFunctor J.obj).EssSurj := ⟨fun X => h.essSurj.mem_essImage X⟩
  letI : (inducedFunctor J.obj).IsEquivalence := {}
  exact (inducedFunctor J.obj).asEquivalence

namespace Semisimple.Framed

universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] (K : IntermediateField ℚ k)
    (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C]

/-- The frame comparison is scalar extension on the nose on Hom spaces. -/
theorem scalarExtension : IsScalarExtension K (forget K C) where
  essSurj := essSurj K (IsMultifusionCategory.semisimple (k := k))
  map_smul _ _ := rfl
  hom A B := by
    let := restrictLinear K C
    let := IsScalarTower.restrictScalars K k (A.obj ⟶ B.obj)
    have bc := isBaseChange A B
    exact ⟨bc.equiv, fun f => (bc.equiv_tmul 1 f).trans (one_smul _ _)⟩

omit [IsAlgClosed k] in
/-- The form is split over the number field itself. -/
theorem split [Finite (SimpleClass C)] : IsSplit K (Framed K C) := by
  intro X hX
  let F := (gradedEquivalence K C).functor
  let := simple_obj F X
  obtain ⟨i,⟨e⟩⟩ := GradedVec.line_iso_simple K (F.obj X)
  exact (bijective_algebraMap_end_map_iff K F (gradedEquivalence K C).fullyFaithfulFunctor X).mp
    (bijective_algebraMap_end_of_iso e (GradedVec.line_scalars K i))

end Semisimple.Framed

universe u

/-- Actual split multifusion descent, including the field-linear category
and the strong monoidal comparison realizing scalar extension. -/
theorem MultifusionCategory.exists_numberField_form (k : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C] :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ (A : Type (u+1)) (_ : Category.{u} A)
      (_ : MultifusionCategory K A) (J : A ⥤ C), IsSplit K A ∧ J.Additive ∧
      Nonempty J.Monoidal ∧ IsScalarExtension K J := by
  obtain ⟨K,nf,P,h⟩ := exists_numberField_coordinates k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact ⟨K,nf,Framed K C,inferInstance,h.multifusion,Framed.forget K C,
    Framed.split K C,inferInstance,⟨h.forgetMonoidal⟩,Framed.scalarExtension K C⟩

end CatLib
