/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The squares between points over a braided category are functorial.
-/
public import CatLib.TwoCategory.Classification.Simplices.Path.Projections

@[expose] public section
/-! # Functoriality of the squares between points -/

universe w u v₁ u₁

open CategoryTheory Bicategory CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification

open Cells GrayWords PathObj

variable {k : Type w} [Field k] {ι : Type} {t i j : ι} {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  {X Y Z : CentralCat.{w, u} k ι E} {p : ∀ i, X.toGrayCat.hom i t} {p' : ∀ i, Y.toGrayCat.hom i t}
  {p'' : ∀ i, Z.toGrayCat.hom i t}

variable (p) in
/-- The projection that forgets squares is the identity on the values of the central functors. -/
theorem cell_compatIso_fst (i : ι) (e : E) : Cells.cell (compatIso (pathCatFst X p) i e).hom = 1 :=
  cell_fstIso X p i e

/-- The second projection is the identity on the values of the central functors. -/
theorem cell_compatIso_snd (hp : ∀ i (x y : X.toGrayCat.hom t t),
    ((X.toGrayCat.left (l := t) (p i)).map x y).IsEquivalence) (i : ι) (e : E) :
    Cells.cell (compatIso (pathCatSnd X p hp) i e).hom = 1 :=
  cell_sndIso X p hp i e

section

variable (Φ : X ⟶ Y) (h : ∀ i, Φ.functor.obj i t (p i) = p' i)

/-- The second side of an endomorphism of a renamed square. -/
theorem snd_castEnd {D : LinearGrayCat.{w, u} k ι} {q : ∀ i, D.hom i t} {x y : squares D q i j}
    (h : x = y) (z : x ⟶ x) : Hom.snd ((LinearTwoCat.castEnd h).obj z) =
      (LinearTwoCat.castEnd (congrArg PathObj.snd h)).obj (Hom.snd z) := by
  subst h; rfl

end

end CatLib.HigherCategory.MultifusionClassification
