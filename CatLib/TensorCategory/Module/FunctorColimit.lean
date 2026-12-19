/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:09:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.LineatorColimit
public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums
public import CatLib.TensorCategory.Module.FunctorCokernel

/-! # Colimits of module functors and preservation by evaluation -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor.Pointwise
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M N J : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [Category* J]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [HasColimitsOfShape J N] [∀ X : C, PreservesColimitsOfShape J (actionLeft N X)]
    {D : J ⥤ ModuleFunctor C M N} {s : Cocone (D ⋙ forget)}
    (h : IsColimit s)
local notation "E" => evaluation M N

/-- Equip a pointwise colimit with the induced module structure. -/
def lifted : Cocone D where
  pt := { toFunctor := s.pt, linear := structureOnPoint h }
  ι := {
    app j := ⟨leg s j, fun X m => (line_fac h X m j).symm⟩
    naturality := by
      intro i j f
      erw [Functor.const_obj_map,Category.comp_id]
      exact Hom.ext (s.w f) }

def desc (t : Cocone D) : (lifted h).pt ⟶ t.pt where
  hom := h.desc (forget.mapCocone t)
  comm X m := by
    apply ext_act h
    intro j
    let f : s.pt ⟶ t.pt.toFunctor := h.desc (forget.mapCocone t)
    have fac (n : M) : (leg s j).app n ≫ f.app n = (t.ι.app j).hom.app n :=
      NatTrans.congr_app (h.fac (forget.mapCocone t) j) n
    change _ ≫ (line h X m).hom ≫ f.app _ = _ ≫ X ⊴ₗ f.app m ≫ _
    rw [line_fac_assoc,fac,← actionHomRight_comp_assoc,fac]
    exact (t.ι.app j).comm X m

def isColimit : IsColimit (lifted h) where
  desc := desc h
  fac t j := Hom.ext (h.fac (forget.mapCocone t) j)
  uniq t f hf := Hom.ext (h.uniq (forget.mapCocone t) f.hom
    (fun j => congrArg (fun u => forget.map u) (hf j)))

instance hasColimits : HasColimitsOfShape J (ModuleFunctor C M N) where
  has_colimit D := ⟨⟨lifted (colimit.isColimit (D ⋙ forget)),isColimit (colimit.isColimit (D ⋙ forget))⟩⟩

instance forget_preserves : PreservesColimitsOfShape J (forget (C := C) (M := M) (N := N)) where
  preservesColimit {D} := preservesColimit_of_preserves_colimit_cocone
    (isColimit (colimit.isColimit (D ⋙ forget))) (colimit.isColimit (D ⋙ forget))

end CatLib.ModuleFunctor.Pointwise

namespace CatLib.RightExactModuleFunctor
open CategoryTheory Limits MonoidalCategory ModuleFunctor
set_option backward.isDefEq.respectTransparency false
variable {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (k : Type*) [Field k] [Abelian M] [Abelian N] [Linear k M] [Linear k N]
    [∀ X : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft N X)]

local notation "P" => rightExactModuleFunctor C M N k

instance createsShape {J : Type} [SmallCategory J] [FinCategory J] :
    CreatesColimitsOfShape J (P).ι where
  CreatesColimit {D} := by
    let L := D ⋙ (P).ι
    let K := (rightExactLinear k M N).lift (L ⋙ forget) (fun j => (D.obj j).property)
    have hc : P (colimit L) := rightExactLinear_of_iso
      (RightExactLinearFunctor.colimit_mem k K) (preservesColimitIso forget L).symm
    exact createsColimitOfFullyFaithfulOfIso (⟨_,hc⟩ : RightExactModuleFunctor C M N k) (Iso.refl _)

/-- Evaluation is right exact without an exactness assumption on the source action. -/
theorem evaluation_rightExact (m : M) : PreservesFiniteColimits (evaluation k C N m) :=
  ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J
    ((P).ι ⋙ forget ⋙ (CategoryTheory.evaluation M N).obj m))⟩

end CatLib.RightExactModuleFunctor
