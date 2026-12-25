/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:16:07 +08:00
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! # Preservation of colimits after imposing natural relations

A pointwise quotient by an arbitrary family of pairs of natural endomorphisms
preserves every colimit preserved by the original functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w


variable {C D J : Type*} [Category* C] [Category* D] [Category* J] {I : Type*}
  {U V : C ⥤ D} (e : U ⟶ V) [∀ X, Epi (e.app X)] (a b : I → (U ⟶ U))

theorem quotient_preserves (H : J ⥤ C) [PreservesColimit H U]
    (rel : ∀ i X, (a i).app X ≫ e.app X = (b i).app X ≫ e.app X)
    (lift : ∀ {X Y} (f : U.obj X ⟶ Y),
      (∀ i, (a i).app X ≫ f = (b i).app X ≫ f) → ∃ g, e.app X ≫ g = f) :
    PreservesColimit H V := by
  constructor
  intro s hs
  let t := isColimitOfPreserves U hs
  let pre (z : Cocone (H ⋙ V)) : Cocone (H ⋙ U) :=
    { pt := z.pt
      ι := {
        app j := e.app (H.obj j) ≫ z.ι.app j
        naturality i j f := by
          change U.map (H.map f) ≫ _ = _ ≫ 𝟙 _
          have h : V.map (H.map f) ≫ z.ι.app j = z.ι.app i := z.w f
          rw [e.naturality_assoc, h, comp_id] } }
  have fac (z : Cocone (H ⋙ V)) (j : J) :
      U.map (s.ι.app j) ≫ t.desc (pre z) = e.app (H.obj j) ≫ z.ι.app j :=
    t.fac _ j
  have eq (z : Cocone (H ⋙ V)) (i : I) :
      (a i).app s.pt ≫ t.desc (pre z) = (b i).app s.pt ≫ t.desc (pre z) := by
    apply t.hom_ext
    intro j
    change U.map (s.ι.app j) ≫ _ = U.map (s.ι.app j) ≫ _
    erw [(a i).naturality_assoc, (b i).naturality_assoc, fac, ← assoc, rel, assoc]
  choose f hf using fun z => lift (t.desc (pre z)) (eq z)
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro z j
    apply (cancel_epi (e.app (H.obj j))).mp
    change _ ≫ V.map (s.ι.app j) ≫ f z = _
    erw [← e.naturality_assoc, hf, fac]
  · intro z m hm
    apply (cancel_epi (e.app s.pt)).mp
    rw [hf]
    apply t.hom_ext
    intro j
    change U.map (s.ι.app j) ≫ _ = U.map (s.ι.app j) ≫ _
    have hj : V.map (s.ι.app j) ≫ m = z.ι.app j := hm j
    erw [fac, e.naturality_assoc, hj]

end CatLib.ModuleObjects
