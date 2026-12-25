/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:57:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Reflection
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian


/-! # The abelian category of linear presheaves
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {k}
open ZeroObject

instance {J : Type v} [Category.{w} J] [HasLimitsOfShape J (ModuleCat.{u} k)] :
    (additiveLinear k X).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le H := by
    rintro ⟨p⟩
    have (j : J) : (p.diag.obj j).Additive := (p.prop_diag_obj j).1
    have (j : J) : (p.diag.obj j).Linear k := (p.prop_diag_obj j).2
    have : (limit p.diag).Additive := by
      constructor
      intro A B f g
      apply (isLimitOfPreserves ((evaluation _ _).obj B) (limit.isLimit p.diag)).hom_ext
      intro j
      change (limit p.diag).map (f+g) ≫ (limit.π p.diag j).app B =
        ((limit p.diag).map f + (limit p.diag).map g) ≫ (limit.π p.diag j).app B
      rw [(limit.π p.diag j).naturality,Functor.map_add,Preadditive.comp_add,
        Preadditive.add_comp,(limit.π p.diag j).naturality,(limit.π p.diag j).naturality]
    have : (limit p.diag).Linear k := by
      constructor
      intro A B f a
      apply (isLimitOfPreserves ((evaluation _ _).obj B) (limit.isLimit p.diag)).hom_ext
      intro j
      change (limit p.diag).map (a • f) ≫ (limit.π p.diag j).app B =
        (a • (limit p.diag).map f) ≫ (limit.π p.diag j).app B
      rw [(limit.π p.diag j).naturality,Functor.map_smul,Linear.comp_smul,
        Linear.smul_comp,(limit.π p.diag j).naturality]
    let e : limit p.diag ≅ H := (limit.isLimit p.diag).conePointUniqueUpToIso p.isLimit
    exact ⟨Functor.additive_of_iso e,Functor.linear_of_iso k e⟩

instance : (additiveLinear k X).ContainsZero where
  exists_zero := ⟨_,isZero_zero _,by
    exact ⟨⟨fun {_ _} {_ _} => by ext; simp⟩,⟨fun _ _ => by ext; simp⟩⟩⟩

instance : (additiveLinear k X).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f,c,hc,h⟩
    exact (additiveLinear k X).prop_of_isLimit hc (fun j => by
      cases j
      · exact h.1
      · exact h.2)

instance : (additiveLinear k X).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f,c,hc,h⟩
    have : (additiveLinear k X).IsClosedUnderColimitsOfShape WalkingParallelPair :=
      ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
        (AsSmall.equiv : WalkingParallelPair ≌ AsSmall.{u} WalkingParallelPair).symm
    exact (additiveLinear k X).prop_of_isColimit hc (fun j => by
      cases j
      · exact h.1
      · exact h.2)

instance : (additiveLinear k X).IsClosedUnderFiniteProducts := ⟨fun _ _ => inferInstance⟩

instance : Abelian (Psh k X) := by infer_instance

instance : PreservesLimits (additiveLinear k X).ι := ⟨@fun _ _ => inferInstance⟩

instance : HasLimits (Psh k X) := ⟨fun _ _ => inferInstance⟩

end CatLib.Kelly.Sketch
