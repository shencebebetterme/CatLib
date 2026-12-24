/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:46:39 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ExtensionDiagram
public import CatLib.CategoryTheory.Homological.Relative.PostConnect

/-! # Equality of extension classes and commuting diagrams

Pullback along the last vertical arrow equals push-forward along
the first exactly when the middle vertical arrow exists.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z : C} {i : X ⟶ Y} {q : Y ⟶ Z}

namespace AllowableExact
open Bar
variable {L : D ⥤ C} (a : L ⊣ U)
  (h : AllowableExact U i q)

local notation "G" => Adjunction.toComonad a
local notation "ε" => Adjunction.counit a
local notation "P" => Bar.power (Comonad.toFunctor (Adjunction.toComonad a))
local notation "T" => Bar.term (Comonad.toFunctor (Adjunction.toComonad a))
local notation "∂" => Bar.d (Adjunction.counit a)
local notation "R" => Bar.augmented (Adjunction.counit a)



attribute [local instance] powerAdditive
attribute [local instance] additive


variable (k : Type*) [CommRing k] [Linear k C]
  {X' Y' Z' : C} {i' : X' ⟶ Y'} {q' : Y' ⟶ Z'}
  (h' : AllowableExact U i' q') (u : X ⟶ X') (v : Z ⟶ Z')

def pullExtension (h' : AllowableExact U i' q') : (R Z).cocycles k X' 1 :=
  ⟨(P 2).map v ≫ h'.extensionMap a, by
    change ∂ 2 Z ≫ (P 2).map v ≫ h'.extensionMap a = 0
    erw [← natural_assoc (ε) 2 v, extensionMap_closed, comp_zero]⟩

theorem pullExtension_i :
    (pullExtension a k v h').val ≫ i' = ∂ 1 Z ≫ (G).map v ≫ h'.sectionMap a := by
  change ((P 2).map v ≫ h'.extensionMap a) ≫ i' = _
  rw [assoc, extensionMap_i]
  exact natural_assoc (ε) 1 v _

theorem precomp_extensionClass :
    precompClass (ε) k X' v 1 (h'.extensionClass a k) =
      (R Z).classOf k X' 1 (pullExtension a k v h') :=
  precompClass_apply (ε) k X' v 1 (h'.extensionCycle a k) _ rfl

variable [Preadditive D] [U.Additive] [U.Faithful]

theorem diagram_iff_class :
    Diagram i q i' q' u v ↔
      precompClass (ε) k X' v 1 (h'.extensionClass a k) =
        (R Z).postClass k u 1 (h.extensionClass a k) := by
  have hc : ((G).map v ≫ h'.sectionMap a) ≫ q' = (ε).app Z ≫ v := by
    rw [assoc, sectionMap_q]
    exact (ε).naturality v
  rw [precomp_extensionClass, extensionClass, Augmented.postClass_apply]
  constructor
  · intro d
    obtain ⟨t, ht, hf⟩ := h.lift_of_diagram a u v d
    apply h'.class_lift_eq k 0 ((G).map v ≫ h'.sectionMap a) t (hc.trans ht.symm) _ _
      (pullExtension_i a k h' v)
    exact (assoc _ _ _).trans hf.symm
  · rw [Augmented.classOf_eq, Augmented.boundary_succ]
    rintro ⟨b, hb⟩
    change (G).obj Z ⟶ X' at b
    change ∂ 1 Z ≫ b = Sub.sub (pullExtension a k v h').val (h.extensionMap a ≫ u) at hb
    apply h.diagram_of_lift a h' u v ((G).map v ≫ h'.sectionMap a - b ≫ i')
    · rw [Preadditive.sub_comp, hc, assoc, h'.zero, comp_zero, sub_zero]
    · erw [Preadditive.comp_sub, ← pullExtension_i a k h' v, ← assoc (∂ 1 Z), hb,
        Preadditive.sub_comp, sub_sub_cancel, assoc]

end AllowableExact

end CatLib
