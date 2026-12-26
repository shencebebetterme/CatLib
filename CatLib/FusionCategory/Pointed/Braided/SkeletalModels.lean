/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Pointed.Braided.Realisation.Properties

@[expose] public section
/-!
# Equivalences of skeletal models fixing the classes of simple objects

* `CatLib.TensorCategory.VecG.exists_isBraidedEquivalence_fix_iff`: some braided equivalence
  `Vec_G^(ω,c) ⥤ Vec_G^(ω',c')` takes every `δ_g` to `δ_g` exactly when the two cocycles differ
  by an abelian coboundary, which is when they have the same diagonal.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Finite G]
  (ζ ζ' : AbelianThreeCocycle.cocycles G kˣ)

/-- A braided equivalence between two skeletal models fixing the classes of the one-dimensional
objects forces equal diagonals, so the cocycles differ by an abelian coboundary. -/
theorem exists_cochain_of_isBraidedEquivalence
    {F : VecG k (AbelianThreeCocycle.associator ζ) ⥤ VecG k (AbelianThreeCocycle.associator ζ')}
    [F.Braided] (hF : IsBraidedEquivalence k F)
    (hfix : ∀ g, Nonempty (F.obj (single k _ g) ≅ single k (AbelianThreeCocycle.associator ζ') g)) :
    ∃ ψ : G → G → kˣ,
      (∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c) ∧
      ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a := by
  refine (AbelianThreeCocycle.cochain_iff_diagonal ζ ζ').mpr fun g => ?_
  have hy := isGroupOfSimples_single k (AbelianThreeCocycle.associator ζ')
  obtain ⟨e, he, hs⟩ := hF.exists_mulEquiv_braiding_self
    (isGroupOfSimples_single k (AbelianThreeCocycle.associator ζ)) hy
    (q := fun g => ζ.1.2 g g) (r := fun g => ζ'.1.2 g g)
    (braiding_single_self ζ) (braiding_single_self ζ')
  have hg : e g = g := hy.eq_of_iso ((he g).some.symm ≪≫ (hfix g).some)
  exact (hs g).symm.trans (congrArg (fun t => ζ'.1.2 t t) hg)

/-- Two skeletal models are equivalent by a braided equivalence fixing the classes of the
one-dimensional objects exactly when their cocycles differ by an abelian coboundary. -/
theorem exists_isBraidedEquivalence_fix_iff :
    (∃ (F : VecG k (AbelianThreeCocycle.associator ζ) ⥤ VecG k (AbelianThreeCocycle.associator ζ'))
        (_ : F.Braided), IsBraidedEquivalence k F ∧
          ∀ g, Nonempty (F.obj (single k _ g) ≅
            single k (AbelianThreeCocycle.associator ζ') g)) ↔
      ∃ ψ : G → G → kˣ,
        (∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c) ∧
        ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a :=
  ⟨fun ⟨_, _, hF, hfix⟩ => exists_cochain_of_isBraidedEquivalence ζ ζ' hF hfix,
    fun ⟨ψ, hω, hc⟩ => exists_isBraidedEquivalence_of_cohomologous ψ hω hc⟩

end VecG

end CatLib.TensorCategory
