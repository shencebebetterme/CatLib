/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Extension

@[expose] public section
/-! # Extensions of equivalences -/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j : ι}

namespace Word

/-- An equivalence between the values of two words, as one between the words. -/
def equivalence {x y : D.Word i j} (e : Bicategory.Equivalence x.1 y.1) :
    Bicategory.Equivalence x y where
  hom := gen e.hom
  inv := gen e.inv
  unit := isoMk e.unit
  counit := isoMk e.counit
  left_triangle := Iso.ext (congrArg Iso.hom e.left_triangle :)

end Word

open Word

/-- The extension of an equivalence is an equivalence. -/
theorem isEquivalence_extend (F : D.resolution.left ⟶ D') (h : (Functor.fn F i j).IsEquivalence) :
    (Functor.fn (extend F) i j).IsEquivalence := by
  refine ⟨fun x y => ?_, fun c => ?_⟩
  · have := h.1 x y
    exact { faithful := ⟨fun h => ((Functor.fn F i j).map x y).map_injective h⟩
            full := ⟨fun θ => ((Functor.fn F i j).map x y).map_surjective θ⟩
            essSurj := ⟨fun p =>
              ⟨_, ⟨isoMk (((Functor.fn F i j).map x y).objObjPreimageIso p.1)⟩⟩⟩ }
  · obtain ⟨b, ⟨e⟩⟩ := h.2 c.1
    exact ⟨b, ⟨equivalence (x := map F b) (y := c) e⟩⟩

end HigherFusion.LinearGrayCat
