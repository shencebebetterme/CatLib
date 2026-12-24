/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:18:59 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ExtensionCycle

/-! # Degreewise splittings of the sequence of bar resolutions

Lift a section and its complementary projection using the
comultiplication. The resulting morphisms are defined in the
original category, but need not commute with the differential.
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

variable [Preadditive D] [U.Additive]

attribute [local instance] powerAdditive

theorem additive : (G).toFunctor.Additive := by
  let := a.left_adjoint_additive
  exact inferInstanceAs (U ⋙ L).Additive

attribute [local instance] additive

omit [Preadditive D] [U.Additive] in
@[reassoc]
theorem coextend_section :
    coextend (G) (h.sectionMap a) ≫ (G).map q = 𝟙 _ := by
  erw [coextend, assoc, ← CategoryTheory.Functor.map_comp, sectionMap_q, (G).right_counit]

@[reassoc]
theorem coextend_retract :
    (G).map i ≫ coextend (G) (h.retractMap a) = 𝟙 _ := by
  rw [coextend_map, i_retractMap, coextend]
  exact (G).right_counit X

theorem coextend_decomposition :
    coextend (G) (h.retractMap a) ≫ (G).map i +
      (G).map q ≫ coextend (G) (h.sectionMap a) = 𝟙 _ := by
  erw [coextend, assoc, ← CategoryTheory.Functor.map_comp, retractMap_i, coextend_map,
    coextend, (G).toFunctor.map_sub, Preadditive.comp_sub, (G).right_counit, sub_add_cancel]

variable (n : ℕ)

/-- Each positive power of the comonad takes the given short
exact sequence to a split short exact sequence. -/
def splitting :
    ((ShortComplex.mk i q h.zero).map ((P) (n+1))).Splitting where
  r := ((P) n).map (coextend (G) (h.retractMap a))
  s := ((P) n).map (coextend (G) (h.sectionMap a))
  f_r := by
    change ((P) n).map ((G).map i) ≫ _ = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, coextend_retract, CategoryTheory.Functor.map_id]
  s_g := by
    change _ ≫ ((P) n).map ((G).map q) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, coextend_section, CategoryTheory.Functor.map_id]
  id := by
    simpa only [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id] using!
      congrArg ((P) n).map (h.coextend_decomposition a)

end AllowableExact

end CatLib
