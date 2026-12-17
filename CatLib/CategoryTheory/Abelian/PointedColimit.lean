/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:19:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CoefficientVanishing
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-! # The coend as a filtered colimit

The category of pointed fibers is essentially small even when the type of all
objects is large. The universal cowedge below therefore constructs the coend
in the original universe of vector spaces. No enlargement of the field or of
the fibers is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Opposite Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)

/-- Any cowedge gives compatible maps on pointed duals by holding the vector fixed. -/
def pointedCocone (s : Cowedge (bifunctor F)) : Cocone (pointedDual F) where
  pt := s.pt
  ι :=
    { app := fun i => ModuleCat.ofHom
        ((TensorProduct.curry (s.π i.unop.obj).hom).flip i.unop.val)
      naturality := by
        intro i j f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro φ
        have h := congrArg (fun p => p.hom (φ ⊗ₜ[k] j.unop.val))
          (Cowedge.condition s f.unop.hom)
        have eq : (F.map f.unop.hom).hom j.unop.val = i.unop.val := f.unop.map_val
        change (s.π j.unop.obj).hom ((F.map f.unop.hom).hom.dualMap φ ⊗ₜ[k] j.unop.val) =
          (s.π i.unop.obj).hom (φ ⊗ₜ[k] i.unop.val)
        rw [← eq]
        exact h }

variable [HasFiniteLimits C] [Preadditive C] [Linear k C] [F.Additive] [F.Linear k]
  [PreservesFiniteLimits F]

section
variable [HasColimit (pointedDual F)]

/-- The cowedge whose apex is the filtered colimit of the pointed duals. -/
def pointedCowedge : Cowedge (bifunctor F) :=
  Cowedge.mk (pointedColimit F)
    (fun X => ModuleCat.ofHom (TensorProduct.lift (pointPairing F X))) (by
      intro X Y f
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro φ x
      exact (atPoint_map F f x φ).symm)

/-- The relations on pointed duals impose exactly the coend relations. -/
def pointedCowedgeIsColimit : IsColimit (pointedCowedge F) := by
  refine Multicofork.IsColimit.mk _ (fun s => colimit.desc _ (pointedCocone F s)) ?_ ?_
  · intro s X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ x
    have h := colimit.ι_desc (pointedCocone F s) (op ((points F).elementsMk X x))
    have hx := congrArg (fun p => p.hom φ) h
    exact hx
  · intro s m hm
    refine colimit.hom_ext (F := pointedDual F) (f := m) (f' := colimit.desc _ (pointedCocone F s)) ?_
    intro i
    rw [colimit.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    have hx := congrArg (fun p => p.hom (φ ⊗ₜ[k] i.unop.val)) (hm i.unop.obj)
    exact hx

end

variable [EssentiallySmall.{u} C]

omit [HasFiniteLimits C] [Preadditive C] [Linear k C] [F.Additive] [F.Linear k]
  [PreservesFiniteLimits F] in
theorem hasPointedColimit : HasColimit (pointedDual F) := by
  have := hasColimitsOfShape_of_essentiallySmall.{u} (points F).Elementsᵒᵖ (ModuleCat.{u} k)
  infer_instance

omit [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] in
theorem preservesPointedColimit :
    PreservesColimit (pointedDual F) (forget (ModuleCat.{u} k)) := by
  have := Functor.isCofiltered_elements (points F)
  let e := equivSmallModel.{u} (points F).Elementsᵒᵖ
  have := IsFiltered.of_equivalence e
  have := preservesColimitsOfShape_of_equiv e.symm (forget (ModuleCat.{u} k))
  infer_instance

/-- Existence of the matrix coefficient coend for an essentially small category. -/
theorem hasCoend : HasCoend (bifunctor F) := by
  have := hasPointedColimit F
  exact ⟨⟨pointedCowedge F, pointedCowedgeIsColimit F⟩⟩

end CatLib.MatrixCoefficient
