/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:17:51 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ExtensionCycle
public import CatLib.CategoryTheory.Homological.Bar.ExtOne
public import CatLib.CategoryTheory.Abelian.UnitExtensions

/-! # Comparing extension classes with ordinary Ext

The cocycle formed by lifting the augmentation maps to the original
extension. The proof uses a morphism of short exact sequences,
so the sign is determined by the ordinary extension class.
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
variable [Preadditive D] [U.Additive] [U.Faithful]
  (k : Type*) [CommRing k] [Linear k C]
local notation "res" => Bar.resolution a

open Abelian
universe w
variable [HasExt.{w} C] in

/-- The image of the relative class is the ordinary extension class. -/
theorem toExtension_class :
    (res Z).toExtension k X 0 (h.extensionClass a k) = h.exact.extClass := by
  obtain ⟨b, hb⟩ := ((res Z).syzygyCycle_bijective k X 1).surjective (h.extensionCycle a k)
  have eq : (R Z).project 1 ≫ b = h.extensionMap a := congrArg Subtype.val hb
  have hi : b ≫ i = (R Z).embed 1 ≫ h.sectionMap a := by
    rw [← cancel_epi ((R Z).project 1), ← assoc, eq, h.extensionMap_i,
      Augmented.project_embed_assoc]
    rfl
  let φ : (R Z).stage 0 ⟶ ShortComplex.mk i q h.zero :=
    { τ₁ := b
      τ₂ := h.sectionMap a
      τ₃ := 𝟙 Z
      comm₁₂ := hi
      comm₂₃ := by
        change h.sectionMap a ≫ q = (ε).app Z ≫ 𝟙 Z
        erw [h.sectionMap_q, comp_id] }
  rw [extensionClass, ← hb, ← Augmented.syzygyClass_apply,
    Augmented.Resolves.toExtension_syzygyClass, Augmented.Resolves.pushClass_apply]
  exact (((res Z).shortExact 0).extClass_naturality h.exact φ).trans (Ext.mk₀_id_comp _)


/-- The extension is split precisely when its class vanishes. -/
theorem extensionClass_eq_zero : h.extensionClass a k = 0 ↔ IsSplitEpi q := by
  let := HasExt.standard C
  rw [← (map_eq_zero_iff _ ((res Z).toExtension_injective k X 0)), toExtension_class]
  constructor
  · intro he
    obtain ⟨s⟩ := splitting_of_extClass_eq_zero h.exact he
    exact IsSplitEpi.mk' ⟨s.s, s.s_g⟩
  · intro hs
    exact extClass_eq_zero_of_isSplitEpi h.exact

variable [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]

/-- Every relative one-extension class is realized by an allowable
short exact sequence with the prescribed end terms. -/
theorem exists_extensionClass (x : relativeExt a Z k X 1) :
    ∃ (Y : C) (i : X ⟶ Y) (q : Y ⟶ Z) (e : AllowableExact U i q),
      e.extensionClass a k = x := by
  let := HasExt.standard C
  obtain ⟨Y, i, q, w, e, he⟩ := exists_shortExact_of_ext_one ((res Z).toExtension k X 0 x)
  have sp := ((res Z).extClass_mem_range k X 0 e).mp ⟨x, he.symm⟩
  refine ⟨Y, i, q, ⟨w, e, sp⟩, (res Z).toExtension_injective k X 0 ?_⟩
  rw [toExtension_class]
  exact he

end AllowableExact

end CatLib
