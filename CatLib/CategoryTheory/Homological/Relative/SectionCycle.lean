/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:38:52 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ExtensionCycle

/-! # Computing extension classes from any chosen splitting

Independence of the lift holds already at the level of explicit coboundaries.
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



variable (k : Type*) [CommRing k] [Linear k C]
  (s : U.obj Z ⟶ U.obj Y) (hs : s ≫ U.map q = 𝟙 (U.obj Z))

/-- The lift adjoint to a section. -/
def sectionLift : (G).obj Z ⟶ Y := (a.homEquiv (U.obj Z) Y).symm s

include hs in
omit [Abelian C] in
theorem sectionLift_q : sectionLift a s ≫ q = (ε).app Z := by
  rw [sectionLift, ← a.homEquiv_naturality_right_symm, hs, a.homEquiv_counit,
    CategoryTheory.Functor.map_id, id_comp]

def sectionFactor : (G).obj ((G).obj Z) ⟶ X :=
  h.lift (∂ 1 Z ≫ sectionLift a s) (by
    rw [assoc, sectionLift_q a s hs]
    exact d_comp_d (ε) 0 Z)

@[reassoc]
theorem sectionFactor_i : h.sectionFactor a s hs ≫ i = ∂ 1 Z ≫ sectionLift a s :=
  h.lift_i _ _

def sectionCycle : (R Z).cocycles k X 1 :=
  ⟨h.sectionFactor a s hs, by
    let := h.mono
    change ∂ 2 Z ≫ h.sectionFactor a s hs = 0
    erw [← cancel_mono i, assoc, sectionFactor_i, ← assoc, d_comp_d, zero_comp, zero_comp]⟩

theorem sectionCycle_class :
    (R Z).classOf k X 1 (h.sectionCycle a k s hs) = h.extensionClass a k := by
  let := h.mono
  rw [extensionClass, Augmented.classOf_eq, Augmented.boundary_succ]
  refine ⟨h.lift (sectionLift a s - h.sectionMap a) (by
    rw [Preadditive.sub_comp, sectionLift_q a s hs, sectionMap_q, sub_self]), ?_⟩
  change ∂ 1 Z ≫ _ = h.sectionFactor a s hs - h.extensionMap a
  rw [← cancel_mono i, assoc, lift_i, Preadditive.comp_sub, Preadditive.sub_comp,
    sectionFactor_i, extensionMap_i]

end AllowableExact

end CatLib
