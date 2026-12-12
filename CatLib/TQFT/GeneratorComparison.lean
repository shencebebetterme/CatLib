module

public import CatLib.TQFT.Evaluation
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Uniqueness of diagram interpretations on generators

A comparison on the structural word category has no naturality conditions
on diagrams containing coupons or bends. Checking just these generators
makes it a monoidal natural isomorphism on the entire quotient.

See Joyal and Street, *The geometry of tensor calculus I*, for free
monoidal presentations and evaluation of progressive diagrams.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace CatLib.TQFT.Presented
open Planar
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*}
    {R : Rules Q} {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : Presented R ⥤ C) [F.Monoidal] [G.Monoidal]

/-- An isomorphism on structural wires with `ε_F ≫ e_𝟙 = ε_G` and
`μ_F ≫ e_(X ⊗ Y) = (e_X ⊗ e_Y) ≫ μ_G`. -/
structure WireComparison where
  wordIso : wires R ⋙ F ≅ wires R ⋙ G
  unit : ε F ≫ wordIso.hom.app (𝟙_ (Word ι)) = ε G
  tensor (X Y : Word ι) : μ F ⟨X⟩ ⟨Y⟩ ≫ wordIso.hom.app (X ⊗ Y) =
      (wordIso.hom.app X ⊗ₘ wordIso.hom.app Y) ≫ μ G ⟨X⟩ ⟨Y⟩

/-- A monoidal comparison on wires respecting every cup and cap.
Its naturality on any additional coupons remains to be checked. -/
structure BoundaryComparison extends WireComparison F G where
  cup (X : Word ι) : F.map (ofDiagram R (.cup X)) ≫ wordIso.hom.app (X ⊗ X.reverse) =
      wordIso.hom.app (𝟙_ (Word ι)) ≫ G.map (ofDiagram R (.cup X))
  cap (X : Word ι) : F.map (ofDiagram R (.cap X)) ≫ wordIso.hom.app (𝟙_ (Word ι)) =
      wordIso.hom.app (X.reverse ⊗ X) ≫ G.map (ofDiagram R (.cap X))

namespace WireComparison
variable {F G} (e : WireComparison F G)
    {X Y Z U V : Word ι}

/-- The naturality square for one diagram `f : X → Y`. -/
def Commutes (f : Planar Q X Y) : Prop :=
  F.map (ofDiagram R f) ≫ e.wordIso.hom.app Y =
    e.wordIso.hom.app X ≫ G.map (ofDiagram R f)

/-- A naturality square for `f ≫ g` is the pasting of the two squares. -/
theorem seq {f : Planar Q X Y} {g : Planar Q Y Z}
    (hf : e.Commutes f) (hg : e.Commutes g) : e.Commutes (f.seq g) := by
  unfold Commutes at *
  change F.map (ofDiagram R f ≫ ofDiagram R g) ≫ _ =
    _ ≫ G.map (ofDiagram R f ≫ ofDiagram R g)
  rw [F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

/-- Tensor compatibility of the boundary comparison transports two
naturality squares to the square for `f ⊗ g`. -/
theorem parallel {f : Planar Q X Y} {g : Planar Q U V}
    (hf : e.Commutes f) (hg : e.Commutes g) : e.Commutes (f.tensor g) := by
  unfold Commutes at *
  change F.map (ofDiagram R f ⊗ₘ ofDiagram R g) ≫ _ =
    _ ≫ G.map (ofDiagram R f ⊗ₘ ofDiagram R g)
  apply (cancel_epi (μ F (⟨X⟩ : Presented R) ⟨U⟩)).mp
  rw [← μ_natural_assoc, e.tensor, ← Category.assoc, tensorHom_comp_tensorHom,
    hf, hg, ← tensorHom_comp_tensorHom, Category.assoc, μ_natural, ← Category.assoc]
  erw [← e.tensor X U, Category.assoc]

end WireComparison

namespace BoundaryComparison
variable {F G} (e : BoundaryComparison F G) {X Y : Word ι}

/-- Generator test. Commutation with coupons implies commutation with all
diagrams, even with arbitrary additional relations `R`. -/
theorem commutes (coupons : ∀ {A B} (q : Q A B), e.Commutes (.coupon q))
    (f : Planar Q X Y) : e.Commutes f := by
  induction f with
  | wire h => exact e.wordIso.hom.naturality h
  | cup A => exact e.cup A
  | cap A => exact e.cap A
  | coupon q => exact coupons q
  | seq _ _ hf hg => exact e.seq hf hg
  | tensor _ _ hf hg => exact e.parallel hf hg

variable (coupons : ∀ {A B} (q : Q A B), e.Commutes (.coupon q))

/-- Extend the prescribed comparison to the category of diagrams. -/
def extend : F ≅ G :=
  NatIso.ofComponents (fun X => e.wordIso.app X.word) (by
    rintro X Y ⟨f⟩
    exact e.commutes coupons f)

instance extend_isMonoidal : (e.extend coupons).hom.IsMonoidal where
  unit := e.unit
  tensor X Y := e.tensor X.word Y.word

include coupons in
/-- Unique extension of a compatible comparison of the generators. -/
theorem existsUnique :
    ∃! i : F ≅ G, i.hom.IsMonoidal ∧
      ∀ X : Word ι, i.hom.app ⟨X⟩ = e.wordIso.hom.app X := by
  refine ⟨e.extend coupons, ⟨inferInstance, fun _ => rfl⟩, ?_⟩
  intro i hi
  exact Iso.ext (NatTrans.ext (funext fun X => hi.2 X.word))

end BoundaryComparison
end CatLib.TQFT.Presented
