/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:02:13 +08:00
-/
module

public import CatLib.TwoCategory.Biequivalence
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # Discrete bilimits, bicolimits and sums of objects

For a family of objects the comparison functors have target a dependent
product of hom categories. Their equivalences give the universal property
on both 1-cells and 2-cells. Both are unique up to adjoint equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
variable {B : Type*} [Bicategory B] {ι : Type*} {D : ι → B} {P Q Z : B}

/-- Postcompose with each projection, sending `f` to `(f ≫ π i)ᵢ`. -/
def project (π : ∀ i, P ⟶ D i) (Z : B) : (Z ⟶ P) ⥤ ∀ i, Z ⟶ D i :=
  Functor.pi' fun i => postcomp Z (π i)

/-- Precompose with each inclusion, sending `f` to `(ι i ≫ f)ᵢ`. -/
def restrict (j : ∀ i, D i ⟶ P) (Z : B) : (P ⟶ Z) ⥤ ∀ i, D i ⟶ Z :=
  Functor.pi' fun i => precomp Z (j i)

/-- A product in the bicategorical sense represents families of arrows into `D`. -/
structure ProductCone (D : ι → B) (P : B) where
  π (i : ι) : P ⟶ D i
  universal (Z : B) : (project π Z).IsEquivalence

/-- A coproduct represents families of arrows out of `D`. -/
structure CoproductCocone (D : ι → B) (P : B) where
  ι₀ (i : ι) : D i ⟶ P
  couniversal (Z : B) : (restrict ι₀ Z).IsEquivalence

namespace ProductCone
variable (p : ProductCone D P)

/-- An arrow with specified projections, chosen using essential surjectivity. -/
def lift (f : ∀ i, Z ⟶ D i) : Z ⟶ P :=
  letI := p.universal Z
  (project p.π Z).objPreimage f

/-- The comparison `lift f ≫ π i ≅ f i`. -/
def liftπ (f : ∀ i, Z ⟶ D i) (i : ι) : p.lift f ≫ p.π i ≅ f i :=
  letI := p.universal Z
  Pi.isoApp ((project p.π Z).objObjPreimageIso f) i

/-- Parallel 2-cells into a product are determined by their projections. -/
theorem hom_ext {f g : Z ⟶ P} {u v : f ⟶ g} (h : ∀ i, u ▷ p.π i = v ▷ p.π i) :
    u = v := by
  let := p.universal Z
  exact (project p.π Z).map_injective (funext h)

/-- Fullness gives the unique 2-cell with the prescribed projected components. -/
theorem existsUnique_cell {f g : Z ⟶ P} (w : ∀ i, f ≫ p.π i ⟶ g ≫ p.π i) :
    ∃! u : f ⟶ g, ∀ i, u ▷ p.π i = w i := by
  let := p.universal Z
  let u := (project p.π Z).preimage (X := f) (Y := g) w
  have t : ∀ i, u ▷ p.π i = w i := by
    intro i
    exact congrFun ((project p.π Z).map_preimage (X := f) (Y := g) w) i
  exact ⟨u, t, fun v hv => p.hom_ext (fun i => (hv i).trans (t i).symm)⟩

/-- Lift isomorphisms in all coordinates to a single invertible 2-cell. -/
def isoMk {f g : Z ⟶ P} (e : ∀ i, f ≫ p.π i ≅ g ≫ p.π i) : f ≅ g :=
  letI := p.universal Z
  (project p.π Z).preimageIso (Pi.isoMk e)

/-- The round trip between two product cones is isomorphic to the identity. -/
def roundTrip (q : ProductCone D Q) : q.lift p.π ≫ p.lift q.π ≅ 𝟙 P :=
  p.isoMk fun i => (α_ _ _ _) ≪≫ (q.lift p.π ◁ᵢ p.liftπ q.π i) ≪≫
    q.liftπ p.π i ≪≫ (λ_ _).symm

/-- A discrete bilimit is unique up to adjoint equivalence. -/
def unique (q : ProductCone D Q) : Bicategory.Equivalence P Q :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (p.roundTrip q).symm (q.roundTrip p)

end ProductCone

namespace CoproductCocone
variable (c : CoproductCocone D P)

/-- Choose an arrow out of the coproduct restricting to the given family. -/
def desc (f : ∀ i, D i ⟶ Z) : P ⟶ Z :=
  letI := c.couniversal Z
  (restrict c.ι₀ Z).objPreimage f

/-- The comparison `ι₀ i ≫ desc f ≅ f i`. -/
def ιDesc (f : ∀ i, D i ⟶ Z) (i : ι) : c.ι₀ i ≫ c.desc f ≅ f i :=
  letI := c.couniversal Z
  Pi.isoApp ((restrict c.ι₀ Z).objObjPreimageIso f) i

/-- Parallel 2-cells out of a coproduct are determined by their restrictions. -/
theorem hom_ext {f g : P ⟶ Z} {u v : f ⟶ g} (h : ∀ i, c.ι₀ i ◁ u = c.ι₀ i ◁ v) :
    u = v := by
  let := c.couniversal Z
  exact (restrict c.ι₀ Z).map_injective (funext h)

/-- Every family of restrictions comes from a unique 2-cell out of the coproduct. -/
theorem existsUnique_cell {f g : P ⟶ Z} (w : ∀ i, c.ι₀ i ≫ f ⟶ c.ι₀ i ≫ g) :
    ∃! u : f ⟶ g, ∀ i, c.ι₀ i ◁ u = w i := by
  let := c.couniversal Z
  let u := (restrict c.ι₀ Z).preimage (X := f) (Y := g) w
  have t : ∀ i, c.ι₀ i ◁ u = w i := by
    intro i
    exact congrFun ((restrict c.ι₀ Z).map_preimage (X := f) (Y := g) w) i
  exact ⟨u, t, fun v hv => c.hom_ext (fun i => (hv i).trans (t i).symm)⟩

/-- Glue component isomorphisms to an invertible 2-cell. -/
def isoMk {f g : P ⟶ Z} (e : ∀ i, c.ι₀ i ≫ f ≅ c.ι₀ i ≫ g) : f ≅ g :=
  letI := c.couniversal Z
  (restrict c.ι₀ Z).preimageIso (Pi.isoMk e)

/-- Restrict the round trip between two coproducts to each summand. -/
def roundTrip (d : CoproductCocone D Q) : c.desc d.ι₀ ≫ d.desc c.ι₀ ≅ 𝟙 P :=
  c.isoMk fun i => (α_ _ _ _).symm ≪≫ (c.ιDesc d.ι₀ i ▷ᵢ d.desc c.ι₀) ≪≫
    d.ιDesc c.ι₀ i ≪≫ (ρ_ _).symm

/-- A discrete bicolimit is unique up to adjoint equivalence. -/
def unique (d : CoproductCocone D Q) : Bicategory.Equivalence P Q :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (c.roundTrip d).symm (d.roundTrip c)

end CoproductCocone

/-- Object-level direct sum. The diagonal composites are identities and
the off-diagonal composites are zero objects of the appropriate hom category. -/
structure DirectSum (D : ι → B) (P : B) extends ProductCone D P, CoproductCocone D P where
  diagonal (i : ι) : ι₀ i ≫ π i ≅ 𝟙 (D i)
  offDiagonal (i j : ι) : i ≠ j → IsZero (ι₀ i ≫ π j)

/-- Finite sums of objects include the empty sum, a zero object. -/
def HasFiniteSums (B : Type*) [Bicategory B] : Prop :=
  ∀ (n : ℕ) (D : Fin n → B), ∃ P, Nonempty (DirectSum D P)

end CatLib.TwoCategory
