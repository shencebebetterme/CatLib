/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:58:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidSpectrum
public import CatLib.CategoryTheory.Monoidal.BraidImage
public import CatLib.RepresentationTheory.FiniteImage

/-! # Property F on braid multiplicity spaces

The action on a multiplicity space is obtained by postcomposition.
Its invariant subspaces inherit a unitary basis and finite image. This
applies to every source object, with no irreducibility assumption.

Based on quantum-topology 4934c65, R1096,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.PropertyF
open CategoryTheory Frobenius RepresentationTheory Module
variable {C : Type*} [Category* C]

/-- Finite braid images persist under application of the linear Hom functor. -/
theorem finite_multiplicities (k : Type*) [Field k] [FusionCategory k C] [BraidedCategory C]
    (h : PropertyF C) (X S : C) (n : ℕ) :
    (Set.range (braidMultiplicityAction k X S n)).Finite := by
  let := h X n
  let f (b : (rep X n).range) := Linear.rightComp k S b.val.asIso.hom
  exact (Set.finite_range f).subset (by rintro _ ⟨b,rfl⟩; exact ⟨(rep X n).rangeRestrict b,rfl⟩)

variable [FusionCategory ℂ C] [BraidedCategory C] (h : PropertyF C) (X S : C) (n : ℕ)

include h in
/-- On any invariant subspace the image is finite and unitarizable.
For dimension at least two, its closure cannot contain the special
unitary group, even after an arbitrary change of basis. -/
theorem nonuniversal (V : Subrepresentation (braidMultiplicityAction ℂ X S n)) :
    (Set.range V.toRepresentation).Finite ∧
    (∃ b : Basis (Fin (finrank ℂ V.toSubmodule)) ℂ V.toSubmodule, ∀ g,
      LinearMap.toMatrix b b (V.toRepresentation g) ∈ Matrix.unitaryGroup _ ℂ) ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (b : Basis ι ℂ V.toSubmodule),
      (_root_.closure (Set.range fun g => LinearMap.toMatrix b b (V.toRepresentation g))).Finite ∧
      ¬ (Matrix.specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) ⊆
        _root_.closure (Set.range fun g => LinearMap.toMatrix b b (V.toRepresentation g)) := by
  have fin := finite_subrepresentation (finite_multiplicities ℂ h X S n) V
  exact ⟨fin,exists_unitary_basis fin,fun b => finite_closure_not_universal fin b⟩

end CatLib.ArtinBraid.PropertyF
