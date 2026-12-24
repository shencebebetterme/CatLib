/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:54:32 +08:00
-/
module

public import CatLib.CategoryTheory.BoundedDerived
public import CatLib.CategoryTheory.DerivedCoherence

/-! # Shift compatibility for derived comparisons

For the comparison `F ⋙ G ≅ P` of exact functors, the derived comparison
commutes with integral shifts. Check this through the localization on all
complexes and then through the fully faithful inclusion of bounded objects.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Category Limits DerivedCategory
open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe a b c
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [HasDerivedCategory.{a} A]
  [HasDerivedCategory.{b} B] [HasDerivedCategory.{c} C]
  {F : A ⥤ B} {G : B ⥤ C} {P : A ⥤ C}
  [F.Additive] [G.Additive] [P.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]

namespace BoundedDerived

/-- The comparison for two derived functors, restricted to bounded objects. -/
def comp (e : F ⋙ G ≅ P) : map F ⋙ map G ≅ map P :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((DerivedCoherence.comp e).app X.obj))
    (fun f => ObjectProperty.hom_ext _ ((DerivedCoherence.comp e).hom.naturality f.hom))

/-- The derived unit comparison on the bounded subcategory. -/
def unit {U : A ⥤ A} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (e : U ≅ 𝟭 A) : map U ≅ 𝟭 (Bounded A) :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((DerivedCoherence.unit e).app X.obj))
    (fun f => ObjectProperty.hom_ext _ ((DerivedCoherence.unit e).hom.naturality f.hom))

/-- The square comparing `Dᵇ(F)` and `D(F)` commutes by construction. -/
def restrictIso (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    map F ⋙ Bounded.ι ≅ Bounded.ι ⋙ F.mapDerivedCategory := Iso.refl _

instance restrictIso_commShift (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] : NatTrans.CommShift (restrictIso F).hom ℤ := by
  unfold restrictIso map
  apply ObjectProperty.commShift_liftCompιIso_hom

/-- The bounded comparison respects the inherited shift constraints. -/
instance comp_commShift (e : F ⋙ G ≅ P) :
    NatTrans.CommShift (comp e).hom ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (Bounded.ι (C := C)) ?_
  have h : whiskerRight (comp e).hom Bounded.ι =
      (associator _ _ _).hom ≫ whiskerLeft (map F) (restrictIso G).hom ≫
        (associator _ _ _).inv ≫ whiskerRight (restrictIso F).hom G.mapDerivedCategory ≫
        (associator _ _ _).hom ≫ whiskerLeft Bounded.ι (DerivedCoherence.comp e).hom ≫
          (restrictIso P).inv := by
    ext X
    dsimp [restrictIso]
    simp
    rfl
  rw [h]
  infer_instance

end BoundedDerived
end CatLib
