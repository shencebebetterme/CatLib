/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:59:42 +08:00
-/
module

public import CatLib.TwoCategory.Semisimple

/-! # Components of simple objects

Douglas–Reutter, §1.2. A nonzero 1-cell with simple target admits
a split counit. Consequently composition through a simple object cannot
kill a pair of nonzero 1-cells. This proves transitivity of the relation
used to define connected components, without taking a transitive closure.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits

variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)] {X Y Z : B}

/-- A nonzero 1-morphism from `X` to `Y` witnesses that they are linked. -/
def Linked (X Y : B) : Prop := ∃ f : X ⟶ Y, ¬ IsZero f

section
variable [LocallyAdditive B] {f : X ⟶ Y} {r : Y ⟶ X}

/-- If `f ⊣ r` has zero counit, the left triangle kills `𝟙 f`. -/
theorem counit_ne_zero (a : Bicategory.Adjunction f r) (hf : ¬ IsZero f) :
    a.counit ≠ 0 := by
  intro h
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have hz : f ◁ (0 : r ≫ f ⟶ 𝟙 Y) = 0 := (precomp Y f).map_zero _ _
  have e := a.left_triangle
  simp only [leftZigzag, bicategoricalComp, h, hz, comp_zero] at e
  have q := congrArg (fun u => (λ_ f).inv ≫ u ≫ (ρ_ f).hom) e
  simpa using q.symm

/-- A right adjoint of a nonzero 1-cell is nonzero. -/
theorem rightAdjoint_ne_zero (a : Bicategory.Adjunction f r) (hf : ¬ IsZero f) :
    ¬ IsZero r := fun hr =>
  counit_ne_zero a hf (((postcomp Y f).map_isZero hr).eq_zero_of_src a.counit)

theorem Linked.symm [HasAdjoints B] (h : Linked X Y) : Linked Y X := by
  obtain ⟨f, hf⟩ := h
  let := HasAdjoints.isLeftAdjoint f
  exact ⟨_, rightAdjoint_ne_zero (Bicategory.Adjunction.ofIsLeftAdjoint f) hf⟩

end

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B]

include k in
/-- In a semisimple hom category, a nonzero map to the simple identity
splits. Applied to the counit this gives a section `𝟙 Y ⟶ r ≫ f`. -/
theorem counit_isSplitEpi [SimpleObject Y] {f : X ⟶ Y} {r : Y ⟶ X}
    (a : Bicategory.Adjunction f r) (hf : ¬ IsZero f) : IsSplitEpi a.counit := by
  let := epi_of_nonzero_to_simple (counit_ne_zero a hf)
  exact (LocallyFiniteSemisimple.semisimple (k := k) (r ≫ f)).isSplitEpi a.counit

variable [HasAdjoints B]

include k in
/-- Nonzero composable 1-cells have nonzero composite when the middle
object is simple. Whiskering the split counit makes `g` a retract of
`r ≫ (f ≫ g)`. -/
theorem comp_ne_zero [SimpleObject Y] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : ¬ IsZero f) (hg : ¬ IsZero g) : ¬ IsZero (f ≫ g) := by
  let := HasAdjoints.isLeftAdjoint f
  let r := Bicategory.rightAdjoint f
  let a := Bicategory.Adjunction.ofIsLeftAdjoint f
  let := counit_isSplitEpi k a hf
  intro h
  have z : IsZero ((r ≫ f) ≫ g) := ((precomp Z r).map_isZero h).of_iso (α_ r f g)
  have t := IsZero.of_epi ((postcomp Y g).map a.counit) z
  exact hg (t.of_iso (λ_ g).symm)

include k in
theorem Linked.trans [SimpleObject Y] (h : Linked X Y) (l : Linked Y Z) : Linked X Z := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := l
  exact ⟨f ≫ g, comp_ne_zero k hf hg⟩

/-- The relation on simple objects is already an equivalence relation. -/
def componentSetoid (B : Type*) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [HasAdjoints B] :
    Setoid {X : B // SimpleObject X} where
  r X Y := Linked X.1 Y.1
  iseqv := {
    refl X := by
      let := X.property
      exact ⟨𝟙 X.val, Simple.not_isZero _⟩
    symm h := Linked.symm h
    trans := fun {X Y Z} h l => by
      let := Y.property
      exact Linked.trans k h l }

/-- Components `π₀` of the simple objects in the bicategory. -/
abbrev Components (B : Type*) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [HasAdjoints B] :=
  Quotient (componentSetoid k B)

end CatLib.TwoCategory
