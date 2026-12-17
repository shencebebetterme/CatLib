/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:19:07 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleCoefficients
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Matrix coefficients of finite sums and subquotients -/

@[expose] public section
noncomputable section
namespace CatLib.finiteRational

open CategoryTheory Limits
open scoped ModuleCat Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k C A : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Ring A] [Algebra k A] (e : A ≃ₗ[k] Module.Dual k C)
local notation "P" => finiteRational e

/-- Containment of all matrix coefficients can be tested on functionals. -/
theorem coefficientSpace_le_of_annihilates (X : (P).FullSubcategory) {W : Submodule k C}
    (h : ∀ a : A, W ≤ LinearMap.ker (e a) → ∀ x : X.obj, a • x = 0) :
    coefficientSpace e X ≤ W := by
  apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
  intro f hf
  obtain ⟨a, rfl⟩ := e.surjective f
  apply (Submodule.mem_dualAnnihilator (e a)).mpr
  exact fun _ hx => (annihilates_iff e X a).mp
    (h a (fun _ hc => (Submodule.mem_dualAnnihilator _).mp hf _ hc)) hx

/-- A basis and its dual give a finite list of coefficients spanning
the coefficient space, even for an infinite-dimensional coalgebra. -/
theorem coefficientSpace_fg (X : (P).FullSubcategory) : (coefficientSpace e X).FG := by
  let b := Module.finBasis k X.obj
  let I := Fin (Module.finrank k X.obj)
  choose c hc using fun p : I × I => X.property.2 (b p.1) (b.coord p.2)
  refine (Submodule.fg_span (R := k) (Set.finite_range c)).of_le ?_
  apply coefficientSpace_le_of_annihilates
  intro a ha x
  have kill (i : I) : a • b i = 0 := by
    apply b.repr.injective
    ext j
    rw [map_zero, Finsupp.zero_apply]
    exact (hc (i, j) a).trans (ha (Submodule.subset_span (Set.mem_range_self _)))
  rw [← b.sum_repr x, Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm a, kill, smul_zero]

/-- Coefficients of a quotient lift to coefficients of the source. -/
theorem coefficientSpace_epi {X Y : (P).FullSubcategory} (f : X ⟶ Y) [Epi f] :
    coefficientSpace e Y ≤ coefficientSpace e X := by
  have surj : Function.Surjective f.hom.hom :=
    (ModuleCat.epi_iff_surjective ((P).ι.map f)).mp inferInstance
  apply coefficientSpace_le_of_annihilates
  intro a ha y
  obtain ⟨x, rfl⟩ := surj y
  rw [← map_smul, (annihilates_iff e X a).mpr ha, map_zero]

theorem coefficientSpace_subquotient {X Y : (P).FullSubcategory} (h : IsSubquotientOf X Y) :
    coefficientSpace e X ≤ coefficientSpace e Y := by
  obtain ⟨_, i, p, _, _⟩ := h
  exact (coefficientSpace_epi e p).trans (coefficientSpace_mono e i)

/-- A finite direct sum creates no new matrix coefficients outside the
sum of the individual coefficient spaces. -/
theorem coefficientSpace_biproduct {ι : Type} [Finite ι] (Y : ι → (P).FullSubcategory) :
    coefficientSpace e (⨁ Y) = ⨆ i, coefficientSpace e (Y i) := by
  let := Fintype.ofFinite ι
  apply le_antisymm
  · apply coefficientSpace_le_of_annihilates
    intro a ha x
    let q := (P).ι.mapBiproduct Y ≪≫ ModuleCat.biproductIsoPi ((P).ι.obj ∘ Y)
    have inj : Function.Injective q.hom.hom := (ModuleCat.mono_iff_injective q.hom).mp inferInstance
    apply inj
    rw [map_smul, map_zero]
    funext i
    exact (annihilates_iff e (Y i) a).mpr
      ((le_iSup (fun j => coefficientSpace e (Y j)) i).trans ha) _
  · exact iSup_le fun i => coefficientSpace_mono e (biproduct.ι Y i)

end CatLib.finiteRational
