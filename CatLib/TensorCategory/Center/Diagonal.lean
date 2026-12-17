/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:02:43 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Subquotients
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-! # The diagonal support of the center (EGNO 7.13.11)

For orthogonal summands `U,V` of the tensor unit, a half-braiding
identifies `(U ⊗ Z) ⊗ V` with `Z ⊗ (U ⊗ V)`, which is zero.
This vanishing passes to every subquotient because tensoring with a
summand of the unit preserves monomorphisms and epimorphisms.

Thus a nonzero off-diagonal block obstructs dominance of the forgetful
functor in a multitensor category. No rigidity or exactness is needed.
-/

@[expose] public section
namespace CatLib.CenterDiagonal

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {U V X Y : C}
    (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

include u v in
/-- Sandwiching a mono between summands of the tensor unit preserves it.
The inclusions of the summands give factorizations through the unitors. -/
theorem mono_component (f : X ⟶ Y) [Mono f] : Mono ((U ◁ f) ▷ V) := by
  have : Mono ((𝟙_ C) ◁ f) := mono_of_mono_fac (leftUnitor_naturality f)
  have : Mono (u.i ▷ X) := inferInstanceAs (Mono (u.map (tensorRight X)).i)
  have : Mono (U ◁ f) := mono_of_mono_fac (whisker_exchange u.i f)
  have : Mono ((U ◁ f) ▷ (𝟙_ C)) := mono_of_mono_fac (rightUnitor_naturality (U ◁ f))
  have : Mono ((U ⊗ X) ◁ v.i) := inferInstanceAs (Mono (v.map (tensorLeft (U ⊗ X))).i)
  exact mono_of_mono_fac (whisker_exchange (U ◁ f) v.i).symm

include u v in
/-- The dual factorization through the projections preserves epimorphisms. -/
theorem epi_component (f : X ⟶ Y) [Epi f] : Epi ((U ◁ f) ▷ V) := by
  have : Epi ((𝟙_ C) ◁ f) := epi_of_epi_fac (leftUnitor_inv_naturality f).symm
  have : Epi (u.r ▷ Y) := inferInstanceAs (Epi (u.map (tensorRight Y)).r)
  have : Epi (U ◁ f) := epi_of_epi_fac (whisker_exchange u.r f).symm
  have : Epi ((U ◁ f) ▷ (𝟙_ C)) := epi_of_epi_fac (rightUnitor_inv_naturality (U ◁ f)).symm
  have : Epi ((U ⊗ Y) ◁ v.r) := inferInstanceAs (Epi (v.map (tensorLeft (U ⊗ Y))).r)
  exact epi_of_epi_fac (whisker_exchange (U ◁ f) v.r)

variable [HasZeroMorphisms C]

/-- Orthogonal summands of the tensor unit have zero tensor product. -/
theorem tensor_isZero (h : u.i ≫ v.r = 0) : IsZero (U ⊗ V) := by
  have : Epi (U ◁ v.r) := inferInstanceAs (Epi (v.map (tensorLeft U)).r)
  have : Mono (u.i ▷ V) := inferInstanceAs (Mono (u.map (tensorRight V)).i)
  apply IsZero.of_epi_eq_zero (U ◁ v.r)
  apply (cancel_mono (u.i ▷ V)).mp
  apply (cancel_mono (λ_ V).hom).mp
  rw [zero_comp, zero_comp, whisker_exchange, Category.assoc, leftUnitor_naturality,
    unitors_equal, ← Category.assoc, rightUnitor_naturality, Category.assoc, h, comp_zero]

variable [∀ Y : C, (tensorLeft Y).PreservesZeroMorphisms]

/-- The half-braiding moves a central object past the first factor to expose
the zero product of the two orthogonal summands. -/
theorem central_isZero (h : u.i ≫ v.r = 0) (Z : Center C) :
    IsZero ((U ⊗ Z.1) ⊗ V) := by
  let e := whiskerRightIso (Z.2.β U).symm V ≪≫ α_ Z.1 U V
  exact ((tensorLeft Z.1).map_isZero (tensor_isZero u v h)).of_iso e

/-- The entire subquotient image of the forgetful functor is diagonal. -/
theorem subquotient_isZero (h : u.i ≫ v.r = 0)
    (hX : subquotientImage (Center.forget C) X) : IsZero ((U ⊗ X) ⊗ V) := by
  obtain ⟨Z, S, i, p, hi, hp⟩ := hX
  have := mono_component u v i
  have := epi_component u v p
  have z := IsZero.of_mono_eq_zero ((U ◁ i) ▷ V) ((central_isZero u v h Z).eq_zero_of_tgt _)
  exact IsZero.of_epi_eq_zero ((U ◁ p) ▷ V) (z.eq_zero_of_src _)

/-- A single nonzero off-diagonal component witnesses failure of dominance. -/
theorem not_dominant (h : u.i ≫ v.r = 0) (hz : ¬ IsZero ((U ⊗ X) ⊗ V)) :
    ¬ IsDominant (Center.forget C) :=
  fun d => hz (subquotient_isZero u v h (d X))

variable {ι : Type*} {A : ι → C} [HasBiproduct A] (e : 𝟙_ C ≅ ⨁ A)
    {i j : ι} (hij : i ≠ j)

include e hij in
/-- In any biproduct decomposition of the unit the `(i,j)` component of
each subquotient of a central object vanishes for `i ≠ j`. -/
theorem offDiagonal_isZero (hX : subquotientImage (Center.forget C) X) :
    IsZero ((A i ⊗ X) ⊗ A j) := by
  let s (a : ι) : Retract (A a) (𝟙_ C) := ((biproduct.bicone A).retract a).trans e.symm.retract
  refine subquotient_isZero (s i) (s j) ?_ hX
  change (biproduct.ι A i ≫ e.inv) ≫ e.hom ≫ biproduct.π A j = 0
  rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_ne A hij]

include e hij in
/-- In a dominant center every off-diagonal block is zero. -/
theorem offDiagonal_isZero_of_dominant (d : IsDominant (Center.forget C)) (X : C) :
    IsZero ((A i ⊗ X) ⊗ A j) :=
  offDiagonal_isZero e hij (d X)

end CatLib.CenterDiagonal
