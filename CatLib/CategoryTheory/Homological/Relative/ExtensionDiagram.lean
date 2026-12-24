/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:45:54 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Postcomp
public import CatLib.CategoryTheory.Homological.Relative.LongExact

/-! # Morphisms between allowable extensions

A map between the free presentations which respects the two endpoints
and the degree-one cycle descends to the middle object.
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

variable [Preadditive D] [U.Additive]

attribute [local instance] powerAdditive
attribute [local instance] additive


variable [U.Faithful] (k : Type*) [CommRing k] [Linear k C]
  {X' Y' Z' : C} {i' : X' ⟶ Y'} {q' : Y' ⟶ Z'}
  (h' : AllowableExact U i' q') (u : X ⟶ X') (v : Z ⟶ Z')

/-- A morphism of short exact sequences with prescribed end maps. -/
def Diagram (i : X ⟶ Y) (q : Y ⟶ Z) (i' : X' ⟶ Y') (q' : Y' ⟶ Z')
    (u : X ⟶ X') (v : Z ⟶ Z') : Prop :=
  ∃ f : Y ⟶ Y', i ≫ f = u ≫ i' ∧ f ≫ q' = q ≫ v

include h h' in
theorem diagram_of_lift (t : (G).obj Z ⟶ Y') (ht : t ≫ q' = (ε).app Z ≫ v)
    (hf : ∂ 1 Z ≫ t = h.extensionMap a ≫ u ≫ i') :
    Diagram i q i' q' u v := by
  let b := h.retractMap a ≫ u ≫ i' + (G).map q ≫ t
  have hb : ∂ 1 Y ≫ b = 0 := by
    dsimp [b]
    rw [Preadditive.comp_add, ← assoc, d_retractMap, Preadditive.neg_comp,
      assoc, neg_add_eq_zero]
    erw [← natural_assoc (ε) 1 q t, hf]
    rfl
  have ep (W : C) : Epi ((ε).app W) := (resolution a W).epi
  have epY := ep Y
  let := (resolution a Y).epi
  obtain ⟨f, he⟩ := ((resolution a Y).exact 0).desc' b hb
  change Y ⟶ Y' at f
  change (ε).app Y ≫ f = b at he
  refine ⟨f, ?_, ?_⟩
  · have := ep X
    erw [← cancel_epi ((ε).app X), ← assoc, ← (ε).naturality i]
    change ((G).map i ≫ (ε).app Y) ≫ f = _
    rw [assoc, he]
    dsimp [b]
    erw [Preadditive.comp_add, ← assoc, h.i_retractMap, ← assoc ((G).map i),
      ← CategoryTheory.Functor.map_comp, h.zero, (G).toFunctor.map_zero, zero_comp,
      add_zero]
  · rw [← cancel_epi ((ε).app Y), ← assoc, he]
    dsimp [b]
    rw [Preadditive.add_comp, assoc, assoc, h'.zero, comp_zero, comp_zero, zero_add,
      assoc, ht, ← assoc]
    erw [(ε).naturality q]
    exact assoc _ _ _

include h in
omit [Preadditive D] [U.Additive] [U.Faithful] in
theorem lift_of_diagram (d : Diagram i q i' q' u v) :
    ∃ t : (G).obj Z ⟶ Y', t ≫ q' = (ε).app Z ≫ v ∧
      ∂ 1 Z ≫ t = h.extensionMap a ≫ u ≫ i' := by
  obtain ⟨f, hi, hq⟩ := d
  refine ⟨h.sectionMap a ≫ f, by rw [assoc, hq, h.sectionMap_q_assoc], ?_⟩
  rw [← assoc, ← h.extensionMap_i, assoc, hi]

end AllowableExact

end CatLib
