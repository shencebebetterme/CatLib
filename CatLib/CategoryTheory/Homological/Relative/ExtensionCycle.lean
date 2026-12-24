/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:17:00 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.AllowableExact
public import CatLib.CategoryTheory.Homological.Bar.YonedaLift
public import CatLib.CategoryTheory.Homological.Bar.MonadTerm
public import CatLib.CategoryTheory.Homological.Bar.Cocycle

/-! # The one-cocycle of an allowable short exact sequence

Lift the augmentation through the epimorphism, then restrict the
first differential to the kernel. This realizes FGS (14) in degree
one and the cocycle used in Corollary 4.17.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z N : C} {i : X ⟶ Y} {q : Y ⟶ Z}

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

/-- A lift of the counit through `q`. -/
def sectionMap : (G).obj Z ⟶ Y :=
  letI := h.split
  (projective_free a (U.obj Z) q ((ε).app Z)).choose

@[reassoc (attr := simp)]
theorem sectionMap_q : h.sectionMap a ≫ q = (ε).app Z := by
  let := h.split
  exact (projective_free a (U.obj Z) q ((ε).app Z)).choose_spec

/-- The complementary projection after passage to the free object. -/
def retractMap : (G).obj Y ⟶ X :=
  h.lift (Sub.sub ((ε).app Y) ((G).map q ≫ h.sectionMap a)) (by
    erw [Preadditive.sub_comp, assoc, h.sectionMap_q, sub_eq_zero]
    exact ((ε).naturality q).symm)

@[reassoc]
theorem retractMap_i :
    h.retractMap a ≫ i = Sub.sub ((ε).app Y) ((G).map q ≫ h.sectionMap a) := h.lift_i _ _

@[reassoc]
theorem i_retractMap [Preadditive D] [U.Additive] : (G).map i ≫ h.retractMap a = (ε).app X := by
  let := h.mono
  let := a.left_adjoint_additive
  let : (G).toFunctor.Additive := inferInstanceAs (U ⋙ L).Additive
  erw [← cancel_mono i, assoc, retractMap_i, Preadditive.comp_sub, ← assoc ((G).map i),
    ← CategoryTheory.Functor.map_comp, h.zero, (G).toFunctor.map_zero, zero_comp, sub_zero]
  exact (ε).naturality i

/-- The factor through `i` defining the extension class. -/
def extensionMap : (G).obj ((G).obj Z) ⟶ X :=
  h.lift (∂ 1 Z ≫ h.sectionMap a) (by
    rw [assoc, sectionMap_q]
    exact d_comp_d (ε) 0 Z)

@[reassoc]
theorem extensionMap_i : h.extensionMap a ≫ i = ∂ 1 Z ≫ h.sectionMap a := h.lift_i _ _

theorem extensionMap_closed : ∂ 2 Z ≫ h.extensionMap a = 0 := by
  let := h.mono
  erw [← cancel_mono i, assoc, extensionMap_i, ← assoc, d_comp_d, zero_comp, zero_comp]

theorem d_retractMap :
    ∂ 1 Y ≫ h.retractMap a = -(((P) 2).map q ≫ h.extensionMap a) := by
  let := h.mono
  erw [← cancel_mono i, assoc, retractMap_i, Preadditive.comp_sub, Preadditive.neg_comp,
    assoc, extensionMap_i, ← Bar.natural_assoc]
  erw [show ∂ 1 Y ≫ (ε).app Y = 0 from d_comp_d (ε) 0 Y, zero_sub]
  rfl

variable (k : Type*) [CommRing k] [Linear k C]

def extensionCycle : (R Z).cocycles k X 1 :=
  ⟨h.extensionMap a, h.extensionMap_closed a⟩

def extensionClass : ((R Z).complex k X).homology 1 :=
  (R Z).classOf k X 1 (h.extensionCycle a k)

end AllowableExact

end CatLib
