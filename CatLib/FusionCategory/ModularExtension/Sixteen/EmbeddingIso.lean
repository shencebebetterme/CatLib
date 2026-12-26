/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.InvolutionEmbedding
public import CatLib.Models.SuperVectorSpaces.Fusion
public import CatLib.TensorCategory.SplitSimple

@[expose] public section
open CatLib
/-!
# Two embeddings of `sVec` with isomorphic fermions are monoidally isomorphic

A linear monoidal functor out of the category `CatLib.SVec` of super vector spaces is
determined, up to monoidal natural isomorphism, by the image of the fermion.

## Main results

* `CatLib.SVec.nonempty_decomposition_simples`: every super vector space is a finite direct
  sum of copies of the unit object and of the fermion.
* `CatLib.SVec.exists_monoidal_natIso`: two additive linear monoidal functors from `SVec`
  to a linear monoidal category whose unit object has scalar endomorphisms, with isomorphic
  images of the odd line, are isomorphic by a monoidal natural isomorphism.
-/

noncomputable section

universe v u

namespace CatLib
open TensorCategory

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
namespace SVec

/-- The two simple super vector spaces: the unit object for `false`, the odd line for
`true`. -/
def simples : Bool → (SVec ℂ)
  | false => 𝟙_ (SVec ℂ)
  | true => (SVec.oddLine ℂ)

/-- There is no non-zero morphism from the unit object to the fermion. -/
theorem hom_unit_fermion_eq_zero (u : 𝟙_ (SVec ℂ) ⟶ (SVec.oddLine ℂ)) : u = 0 := by
  by_contra h
  have := isIso_of_hom_simple h
  exact (oddLine_not_unit ℂ) ⟨(asIso u).symm⟩

/-- There is no non-zero morphism from the odd line to the unit object. -/
theorem hom_fermion_unit_eq_zero (u : (SVec.oddLine ℂ) ⟶ 𝟙_ (SVec ℂ)) : u = 0 := by
  by_contra h
  have := isIso_of_hom_simple h
  exact (oddLine_not_unit ℂ) ⟨asIso u⟩

/-- Every endomorphism of a simple super vector space is a scalar. -/
theorem exists_eq_smul_id_of_simple (X : (SVec ℂ)) [Simple X] (u : X ⟶ X) :
    ∃ c : ℂ, u = c • 𝟙 X := by
  have : FiniteDimensional ℂ (X ⟶ X) := AdmitsLocallyFinite.finite_hom X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ u
  exact ⟨c, hc.symm⟩

/-- Every super vector space is a finite direct sum of copies of the unit object and of the
fermion. -/
theorem nonempty_decomposition_simples (Z : (SVec ℂ)) : Nonempty (Decomposition simples Z) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := (SVec ℂ))
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ Z
  have h : ∀ a : SimpleClass (SVec ℂ), ∃ s, Nonempty (a.rep ≅ simples s) := fun a => by
    rcases simple_iso_unit_or_odd ℂ a.rep with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose σ hσ using h
  exact ⟨D.mapIso σ fun a => (hσ a).some⟩

/-- **Embeddings of `sVec` are determined by the image of the fermion.**  Let `M` be a linear
monoidal category over `ℂ` whose unit object has scalar endomorphisms, and `G₁`, `G₂` two
additive linear monoidal functors from the category of super vector spaces to `M`.  If the
images of the odd line under `G₁` and `G₂` are isomorphic, then `G₁` and `G₂` are isomorphic
by a monoidal natural isomorphism.

This is `CatLib.TensorCategory.exists_monoidal_natIso_of_involution` for the fermion. -/
theorem exists_monoidal_natIso {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]
    (hend : ∀ f : 𝟙_ M ⟶ 𝟙_ M, ∃ c : ℂ, f = c • 𝟙 _) (G₁ G₂ : (SVec ℂ) ⥤ M)
    [G₁.Monoidal] [G₂.Monoidal] [G₁.Additive] [G₂.Additive] [G₁.Linear ℂ] [G₂.Linear ℂ]
    (i : G₁.obj (SVec.oddLine ℂ) ≅ G₂.obj (SVec.oddLine ℂ)) :
    ∃ e : G₁ ≅ G₂, NatTrans.IsMonoidal e.hom := by
  obtain ⟨φ⟩ := Fermionic.oddLine.square
  refine exists_monoidal_natIso_of_involution φ (fun Z => ?_)
    (exists_eq_smul_id_of_simple _) (exists_eq_smul_id_of_simple _) hom_unit_fermion_eq_zero
    hom_fermion_unit_eq_zero hend G₁ G₂ i
  obtain ⟨D⟩ := nonempty_decomposition_simples Z
  exact ⟨D.mapIso id fun s => by cases s <;> exact Iso.refl _⟩

end SVec

end CatLib
