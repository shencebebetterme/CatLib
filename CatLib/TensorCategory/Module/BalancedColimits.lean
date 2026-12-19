/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:52:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedLinear
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! # Computing colimits of balanced functors pointwise -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Limits Opposite
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
set_option maxHeartbeats 650000
universe v
variable {A B M V : Type*} [Category* A] [Category* B] [Category* M] [Category* V]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A M]
set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Category* J] [HasColimitsOfShape J V]
    {D : J ⥤ BalancedBifunctor A B M V} {s : Cocone D}
    (h : IsColimit (forget.mapCocone s))

/-- The ordinary mediating transformation respects the balancing. -/
def balancedDesc (t : Cocone D) : s.pt ⟶ t.pt where
  hom := h.desc (forget.mapCocone t)
  comm b a m := by
    apply (isColimitOfPreserves ((evaluation _ _).obj (b ⊙ᵣ a,m)) h).hom_ext
    intro j
    have fac (x : B × M) : (s.ι.app j).hom.app x ≫
        (h.desc (forget.mapCocone t)).app x = (t.ι.app j).hom.app x :=
      NatTrans.congr_app (h.fac (forget.mapCocone t) j) x
    change (s.ι.app j).hom.app (b ⊙ᵣ a,m) ≫ _ = (s.ι.app j).hom.app (b ⊙ᵣ a,m) ≫ _
    erw [← Category.assoc,← (s.ι.app j).comm,Category.assoc,fac,← Category.assoc,fac]
    exact (t.ι.app j).comm b a m

instance forget_reflectsColimitsOfShape :
    ReflectsColimitsOfShape J (forget (C := A) (M := B) (N := M) (E := V)) where
  reflectsColimit := by
    intro K
    constructor
    intro c hc
    refine ⟨⟨balancedDesc hc,fun t j => Hom.ext (hc.fac (forget.mapCocone t) j),?_⟩⟩
    intro t f hf
    apply Hom.ext
    exact hc.uniq (forget.mapCocone t) f.hom (fun j => congrArg (fun u => forget.map u) (hf j))
end CatLib.BalancedBifunctor
