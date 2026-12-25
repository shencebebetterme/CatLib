/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:15:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Density
public import Mathlib.CategoryTheory.Idempotents.Basic


/-! # One abelian test category detects equivalences

A right exact linear functor between small finitely cocomplete linear
categories is an equivalence as soon as restriction on right exact
functors to the opposite category of modules is an equivalence.
No kernels in the source or target are required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {C D : Type u} [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

section Retracts

open Idempotents
variable {A B : Type*} [Category* A] [Category* B]

/-- Finite colimits already split idempotents. -/
theorem complete (A : Type*) [Category* A] [HasFiniteColimits A] :
    IsIdempotentComplete A :=
  isIdempotentComplete_iff_opposite.mp
    ((isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent Aᵒᵖ).mpr
      fun _ _ _ => inferInstance)

theorem in_image (G : A ⥤ B) [G.Full] [G.Faithful] [IsIdempotentComplete A]
    {X : A} {Y : B} (i : Y ⟶ G.obj X) (p : G.obj X ⟶ Y) (h : i ≫ p = 𝟙 Y) :
    G.essImage Y := by
  let e := G.preimage (p ≫ i)
  have he : G.map e = p ≫ i := G.map_preimage _
  have hee : e ≫ e = e := G.map_injective (by rw [G.map_comp,he,assoc,← assoc i,h,id_comp])
  obtain ⟨Z,j,q,hj,hq⟩ := IsIdempotentComplete.idempotents_split X e hee
  refine ⟨Z,⟨⟨G.map j ≫ p, i ≫ G.map q, ?_, ?_⟩⟩⟩
  · rw [assoc, ← assoc p, ← he, ← G.map_comp, ← G.map_comp, ← hq, ← assoc, ← assoc j, hj,
      id_comp, hj, G.map_id]
  · rw [assoc, ← G.map_comp_assoc, hq, he, assoc, h, comp_id, h]

end Retracts

variable {k} (F : Rex k C D) [HasFiniteColimits C] [HasFiniteColimits D]

theorem essSurj [(pullLex F).IsEquivalence] : F.obj.EssSurj := by
  have := (fullyFaithful F).full
  have := (fullyFaithful F).faithful
  have := complete C
  refine ⟨fun Y => ?_⟩
  obtain ⟨X,i,p,h⟩ := retract F Y
  exact in_image F.obj i p h

theorem detect_lex [(pullLex F).IsEquivalence] : F.obj.IsEquivalence :=
  ⟨(fullyFaithful F).faithful,(fullyFaithful F).full,essSurj F⟩

/-- The single-target test in right exact form. -/
theorem detect [(restrict F (ModuleCat.{u} k)ᵒᵖ).IsEquivalence] : F.obj.IsEquivalence :=
  have : (pullLex F).IsEquivalence := pull_isEquivalence (ModuleCat.{u} k) F
  detect_lex F

end CatLib.Kelly
