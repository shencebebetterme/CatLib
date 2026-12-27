/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: cohomologous abelian cocycles give braided
equivalent categories.
-/
public import CatLib.Models.GradedVec.Scalar.Cohomologous
public import CatLib.TensorCategory.BraidedEquivalence
public import CatLib.Models.GradedVec.Scalar.Braided

@[expose] public section
/-!
# Cohomologous abelian cocycles give braided equivalent categories `Vec_G^(ω,c)`

Let `(ω, c)` and `(ω', c')` be abelian 3-cocycles on a commutative group `G` that differ by
the coboundary of a 2-cochain `ψ`: the associators as in
`CatLib.TensorCategory.VecG.isTensorEquivalent_of_cohomologous`, and the braiding scalars by
`ψ a b * c a b = c' a b * ψ b a`. The relabelling functor `CatLib.TensorCategory.VecG.relabel` with the
scalars `ψ g h` as tensorator is then braided
(`CatLib.TensorCategory.VecG.isBraidedEquivalent_of_cohomologous`), and it fixes the one-dimensional objects
(`CatLib.TensorCategory.VecG.exists_isBraidedEquivalence_of_cohomologous`).
-/

namespace CatLib.TensorCategory

namespace VecG

universe u v

open CategoryTheory MonoidalCategory groupCohomology

/-- For cohomologous abelian 3-cocycles the relabelling functor is a braided equivalence
`Vec_G^(ω,c) ⥤ Vec_G^(ω',c')`; it takes `δ_g` to `δ_g`. -/
theorem exists_isBraidedEquivalence_of_cohomologous {k : Type u} [Field k] {G : Type v}
    [CommGroup G] {ζ ζ' : AbelianThreeCocycle.cocycles G kˣ} (ψ : G → G → kˣ)
    (h : ∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c)
    (hc : ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a) :
    ∃ (F : VecG k (AbelianThreeCocycle.associator ζ) ⥤ VecG k (AbelianThreeCocycle.associator ζ'))
      (_ : F.Braided), IsBraidedEquivalence k F ∧
        ∀ g, Nonempty (F.obj (single k (AbelianThreeCocycle.associator ζ) g) ≅
          single k (AbelianThreeCocycle.associator ζ') g) := by
  let hM : (relabel (ω := AbelianThreeCocycle.associator ζ)
      (AbelianThreeCocycle.associator ζ')).Monoidal :=
    relabelMonoidal (ω := AbelianThreeCocycle.associator ζ)
      (ω' := AbelianThreeCocycle.associator ζ') ψ (fun a b c => by
        change ζ.1.1 a b c = ζ'.1.1 a b c * associatorCoboundary ψ a b c
        rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq', mul_comm (ψ (a*b) c),
          ← mul_assoc, ← mul_assoc, h])
  let hB : (relabel (ω := AbelianThreeCocycle.associator ζ)
      (AbelianThreeCocycle.associator ζ')).Braided :=
    { hM with
      braided := fun X Y => by
        change (tensorator (ω' := AbelianThreeCocycle.associator ζ') ψ X Y).hom ≫
            relabelMap (AbelianThreeCocycle.associator ζ') (braidingIso ζ.1.2 X Y).hom =
          (braidingIso ζ'.1.2 (relabelObj (AbelianThreeCocycle.associator ζ') X)
            (relabelObj (AbelianThreeCocycle.associator ζ') Y)).hom ≫
            (tensorator (ω' := AbelianThreeCocycle.associator ζ') ψ Y X).hom
        rw [tensorator_hom, tensorator_hom, braidingIso_hom, braidingIso_hom, relabelMap_mono,
          mono_comp_mono, mono_comp_mono]
        refine mono_congr ?_ ?_
        · rintro ⟨x, y⟩
          rfl
        · rintro ⟨x, y⟩
          change (ψ (X.deg x) (Y.deg y) : k) * (ζ.1.2 (X.deg x) (Y.deg y) : k) =
            (ζ'.1.2 (X.deg x) (Y.deg y) : k) * (ψ (Y.deg y) (X.deg x) : k)
          rw [← Units.val_mul, ← Units.val_mul, hc] }
  exact ⟨relabel (AbelianThreeCocycle.associator ζ'), hB,
    ⟨IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩, fun _ => ⟨Iso.refl _⟩⟩

/-- Cohomologous abelian 3-cocycles give braided equivalent categories: over a field `k`, if
the abelian 3-cocycles `(ω, c)` and `(ω', c')` differ by the coboundary of a 2-cochain `ψ`,
then `Vec_G^(ω,c)` and `Vec_G^(ω',c')` are braided equivalent. -/
theorem isBraidedEquivalent_of_cohomologous {k : Type u} [Field k] {G : Type v} [CommGroup G]
    {ζ ζ' : AbelianThreeCocycle.cocycles G kˣ} (ψ : G → G → kˣ)
    (h : ∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c)
    (hc : ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a) :
    IsBraidedEquivalent k (VecG k (AbelianThreeCocycle.associator ζ))
      (VecG k (AbelianThreeCocycle.associator ζ')) := by
  obtain ⟨F, hB, hF, -⟩ := exists_isBraidedEquivalence_of_cohomologous ψ h hc
  exact ⟨F, hB, hF⟩

end VecG

end CatLib.TensorCategory
