/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:02:13 +08:00
-/
module
public import Mathlib.Data.Fintype.EquivFin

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

/-- Test an endomorphism of the identity 1-cell on the projections.
Only the product universal property is needed, even for the empty family. -/
theorem eq_id {ω : 𝟙 P ⟶ 𝟙 P}
    (h : ∀ i, (λ_ (p.π i)).inv ≫ ω ▷ p.π i ≫ (λ_ (p.π i)).hom = 𝟙 (p.π i)) :
    ω = 𝟙 (𝟙 P) := by
  apply p.hom_ext
  intro i
  rw [← cancel_epi (λ_ (p.π i)).inv, ← cancel_mono (λ_ (p.π i)).hom]
  simp only [Category.assoc, h, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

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

@[simp] theorem isoMk_hom_π {f g : Z ⟶ P} (e : ∀ i, f ≫ p.π i ≅ g ≫ p.π i) (i : ι) :
    (p.isoMk e).hom ▷ p.π i = (e i).hom := by
  let := p.universal Z
  exact congrFun ((project p.π Z).map_preimage (X := f) (Y := g) (Pi.isoMk e).hom) i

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

/-- Projection and inclusion across a change of apex have the same
composite, up to the counit and bicategory constraints. -/
def DirectSum.compositeIso (s : DirectSum D Q) (e : Bicategory.Equivalence P Q) (i j : ι) :
    (s.ι₀ i ≫ e.inv) ≫ e.hom ≫ s.π j ≅ s.ι₀ i ≫ s.π j :=
  (α_ _ _ _) ≪≫ (s.ι₀ i ◁ᵢ ((α_ _ _ _).symm ≪≫ e.counit ▷ᵢ s.π j ≪≫ λ_ _))

/-- Both universal properties and the diagonal relations are invariant
under equivalence of the apex. -/
def DirectSum.transport (s : DirectSum D Q) (e : Bicategory.Equivalence P Q) :
    DirectSum D P where
  π i := e.hom ≫ s.π i
  ι₀ i := s.ι₀ i ≫ e.inv
  universal Z := by
    let := s.universal Z
    have t : (postcompEquivalence e Z).functor ⋙ project s.π Z ≅
        project (D := D) (fun i => e.hom ≫ s.π i) Z :=
      NatIso.pi' (fun i => associatorNatIsoLeft Z e.hom (s.π i))
    exact Functor.isEquivalence_of_iso t
  couniversal Z := by
    let := s.couniversal Z
    have t : (precompInvEquivalence e Z).functor ⋙ restrict s.ι₀ Z ≅
        restrict (D := D) (fun i => s.ι₀ i ≫ e.inv) Z :=
      NatIso.pi' (fun i => (associatorNatIsoRight (s.ι₀ i) e.inv Z).symm)
    exact Functor.isEquivalence_of_iso t
  diagonal i := s.compositeIso e i i ≪≫ s.diagonal i
  offDiagonal i j h := (s.offDiagonal i j h).of_iso (s.compositeIso e i j)

/-- Finite sums of objects include the empty sum, a zero object. -/
def HasFiniteSums (B : Type*) [Bicategory B] : Prop :=
  ∀ (n : ℕ) (D : Fin n → B), ∃ P, Nonempty (DirectSum D P)

/-- Reindex the summands without changing the apex. -/
def DirectSum.reindex {J : Type*} (p : DirectSum D P) (e : J ≃ ι) :
    DirectSum (fun j => D (e j)) P where
  π j := p.π (e j)
  ι₀ j := p.ι₀ (e j)
  diagonal j := p.diagonal (e j)
  offDiagonal i j h := p.offDiagonal _ _ (e.injective.ne h)
  universal Z := by
    let := p.universal Z
    exact inferInstanceAs (project p.π Z ⋙ (Pi.equivalenceOfEquiv (fun i => Z ⟶ D i) e).inverse).IsEquivalence
  couniversal Z := by
    let := p.couniversal Z
    exact inferInstanceAs (restrict p.ι₀ Z ⋙ (Pi.equivalenceOfEquiv (fun i => D i ⟶ Z) e).inverse).IsEquivalence

/-- Finite sums indexed by an arbitrary finite type, in any universe. -/
theorem HasFiniteSums.exists_directSum (h : HasFiniteSums B) [Finite ι] (x : ι → B) :
    ∃ Q, Nonempty (DirectSum x Q) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨Q, ⟨p⟩⟩ := h n fun j => x (e.symm j)
  exact ⟨Q, ⟨by simpa only [e.symm_apply_apply] using p.reindex e⟩⟩

/-- A finite family admits simultaneous inclusions and projections. -/
theorem HasFiniteSums.exists_retract_family (h : HasFiniteSums B) [Finite ι] (x : ι → B) :
    ∃ Q : B, ∀ i, ∃ (u : x i ⟶ Q) (v : Q ⟶ x i), Nonempty (u ≫ v ≅ 𝟙 (x i)) := by
  obtain ⟨Q, ⟨p⟩⟩ := h.exists_directSum x
  exact ⟨Q, fun i => ⟨p.ι₀ i, p.π i, ⟨p.diagonal i⟩⟩⟩

end CatLib.TwoCategory
