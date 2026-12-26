/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Sixteen.Structure
public import CatLib.TensorCategory.SelfBraidingTraceSum

@[expose] public section
open CatLib
/-!
# The trace formula for the invariant of a minimal extension of super vector spaces

Let `(M, ι)` be a minimal extension of `sVec`, `ψ` the image of the fermion and `ξ` the
braiding invariant `CatLib.TensorCategory.Sixteen.IsInvariant`.  For an object `U` of `M` let `τ(U)` be the
sum of the traces of the braiding of `U` with itself on the spaces of morphisms `𝟙 ⟶ U ⊗ U`
and `ψ ⟶ U ⊗ U`, and `n(U)` the sum of the dimensions of these two spaces.  Then every odd
object `U` satisfies `τ(U) = ξ √n(U)`.

The proof uses no pivotal structure.  An odd object is a direct sum of odd simple objects, and
the braiding of a direct sum with itself only has diagonal blocks.  In the Ising type the odd
simple objects are isomorphic to one object `σ`, with `τ(σ) = r₁ + r₂ = ξ √2` and two
morphisms into each `σ ⊗ σ`; in the pointed type they braid with themselves by `ξ`, and each
product of two of them is `𝟙` or `ψ`.

## Main results

* `CatLib.TensorCategory.IsMinimalExtension.exists_finrank_selfBraidingTrace_of_simple`: the odd simple
  objects.
* `CatLib.TensorCategory.IsMinimalExtension.selfBraidingTrace_add_eq_mul_sqrt`: the trace formula.
-/

namespace CatLib.TensorCategory

namespace Sixteen

open CategoryTheory MonoidalCategory Limits

universe v u

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {ι : (SVec ℂ) ⥤ M}

/-- A retract of an odd object is odd. -/
theorem IsOdd.of_retract {X X' : M} (r : Retract X' X) (h : IsOdd ι X) : IsOdd ι X' :=
  (isOdd_iff_anticentralize X').2
    (doubleBraiding_of_retract_of_smul r ((isOdd_iff_anticentralize X).1 h))

/-- An object isomorphic to an odd object is odd. -/
theorem IsOdd.of_iso {X X' : M} (e : X ≅ X') (h : IsOdd ι X) : IsOdd ι X' :=
  h.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

variable [ι.Braided]

/-- **The odd simple objects of a minimal extension of super vector spaces.**  Let `ξ` be the
invariant of the extension and `ψ` the image of the fermion.  There is a number `N`, equal to
`2` in the Ising type and to `1` in the pointed type, such that for all odd simple objects `S`
and `S'` the spaces of morphisms from `𝟙` and from `ψ` to `S ⊗ S'` have total dimension `N`,
and the traces of the braiding of `S` with itself on the morphisms from `𝟙` and from `ψ` to
`S ⊗ S` add up to `ξ √N`. -/
theorem _root_.CatLib.TensorCategory.IsMinimalExtension.exists_finrank_selfBraidingTrace_of_simple
    (hι : IsMinimalExtension ι) {ξ : ℂ} (h : IsInvariant ι ξ) :
    ∃ N : ℕ,
      (∀ S S' : M, Simple S → Simple S' → IsOdd ι S → IsOdd ι S' →
        Module.finrank ℂ (𝟙_ M ⟶ S ⊗ S') + Module.finrank ℂ (ι.obj (SVec.oddLine ℂ) ⟶ S ⊗ S') = N) ∧
      ∀ S : M, Simple S → IsOdd ι S →
        selfBraidingTrace ℂ (𝟙_ M) S + selfBraidingTrace ℂ (ι.obj (SVec.oddLine ℂ)) S =
          ξ * ((Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
  have := hι.isFusion
  have hsf := hι.simple_fermion
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have hfin : ∀ Y W : M, Module.Finite ℂ (Y ⟶ W) := fun Y W => AdmitsLocallyFinite.finite_hom Y W
  have := AdmitsLocallyFinite.hasKernels ℂ M
  have h1s : Simple (𝟙_ M) := AdmitsTensor.simple_unit ℂ M
  obtain ⟨eψ⟩ := nonempty_map_fermion_tensor_iso_unit ι
  rcases hι.exists_ising_or_pointed with
    ⟨σ, hσ, ho, -, -, hall, -, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a, ha, ho, -, -, -, hall, hinv⟩
  · -- Ising type
    have hiso : ∀ X : M, Simple X → IsOdd ι X → Nonempty (X ≅ σ) := by
      intro X hX hoX
      rcases hall X hX with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | h
      · exact ((hι.isEmpty_iso_unit_of_isOdd hoX).false u).elim
      · exact ((hι.isEmpty_iso_fermion_of_isOdd hoX).false u).elim
      · exact h
    have hi : b.inl ≫ t.inv ≠ 0 := by
      intro h0
      apply id_nonzero (𝟙_ M)
      have h2 : b.inl = (b.inl ≫ t.inv) ≫ t.hom := by simp
      rw [← b.inl_fst, h2, h0, zero_comp, zero_comp]
    have hj : b.inr ≫ t.inv ≠ 0 := by
      intro h0
      apply id_nonzero (ι.obj (SVec.oddLine ℂ))
      have h2 : b.inr = (b.inr ≫ t.inv) ≫ t.hom := by simp
      rw [← b.inr_snd, h2, h0, zero_comp, zero_comp]
    have hspan₁ := exists_eq_smul_inl_comp b hb t
      (AdmitsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ M)) hι.hom_unit_fermion_eq_zero
    have hspan₂ := exists_eq_smul_inr_comp b hb t
      (AdmitsLocallyFinite.bijective_algebraMap_end ℂ (ι.obj (SVec.oddLine ℂ)))
      hι.hom_fermion_unit_eq_zero
    obtain ⟨r₁, hr₁⟩ := hspan₁ ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom)
    obtain ⟨r₂, hr₂⟩ := hspan₂ ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom)
    have hd₁ : Module.finrank ℂ (𝟙_ M ⟶ σ ⊗ σ) = 1 :=
      finrank_eq_one _ hi fun w => by
        obtain ⟨c, hc⟩ := hspan₁ w
        exact ⟨c, hc.symm⟩
    have hd₂ : Module.finrank ℂ (ι.obj (SVec.oddLine ℂ) ⟶ σ ⊗ σ) = 1 :=
      finrank_eq_one _ hj fun w => by
        obtain ⟨c, hc⟩ := hspan₂ w
        exact ⟨c, hc.symm⟩
    refine ⟨2, fun S S' hS hS' hoS hoS' => ?_, fun S hS hoS => ?_⟩
    · obtain ⟨φ⟩ := hiso S hS hoS
      obtain ⟨φ'⟩ := hiso S' hS' hoS'
      rw [(Linear.homCongr ℂ (Iso.refl (𝟙_ M)) (φ ⊗ᵢ φ')).finrank_eq,
        (Linear.homCongr ℂ (Iso.refl (ι.obj (SVec.oddLine ℂ))) (φ ⊗ᵢ φ')).finrank_eq, hd₁, hd₂]
    · obtain ⟨φ⟩ := hiso S hS hoS
      rw [selfBraidingTrace_congr ℂ (Iso.refl (𝟙_ M)) φ,
        selfBraidingTrace_congr ℂ (Iso.refl (ι.obj (SVec.oddLine ℂ))) φ,
        selfBraidingTrace_of_comp_braiding_eq_smul ℂ hi hspan₁ hr₁,
        selfBraidingTrace_of_comp_braiding_eq_smul ℂ hj hspan₂ hr₂, Nat.cast_ofNat]
      exact (hι.mul_sqrt_two_eq_of_isInvariant h ho hi hj hr₁ hr₂).symm
  · -- pointed type
    have hinvψ : CatLib.IsTensorInvertible (ι.obj (SVec.oddLine ℂ)) :=
      ⟨_, ⟨eψ⟩, ⟨eψ⟩⟩
    have hiso : ∀ X : M, Simple X → IsOdd ι X →
        Nonempty (X ≅ a) ∨ Nonempty (X ≅ ι.obj (SVec.oddLine ℂ) ⊗ a) := by
      intro X hX hoX
      rcases hall X hX with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | h
      · exact ((hι.isEmpty_iso_unit_of_isOdd hoX).false u).elim
      · exact ((hι.isEmpty_iso_fermion_of_isOdd hoX).false u).elim
      · exact h
    have hss : ∀ S S' : M, Simple S → Simple S' → IsOdd ι S → Simple (S ⊗ S') := by
      intro S S' hS hS' hoS
      rcases hiso S hS hoS with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · have := hinv.simple_tensor S'
        exact Simple.of_iso (whiskerRightIso φ S')
      · have := hinv.simple_tensor S'
        have := hinvψ.simple_tensor (a ⊗ S')
        exact Simple.of_iso (whiskerRightIso φ S' ≪≫ α_ (ι.obj (SVec.oddLine ℂ)) a S')
    have hone : ∀ S S' : M, Simple S → Simple S' → IsOdd ι S → IsOdd ι S' →
        Module.finrank ℂ (𝟙_ M ⟶ S ⊗ S') + Module.finrank ℂ (ι.obj (SVec.oddLine ℂ) ⟶ S ⊗ S') = 1 := by
      intro S S' hS hS' hoS hoS'
      have hs := hss S S' hS hS' hoS
      have hc : Centralizes (ι.obj (SVec.oddLine ℂ)) (S ⊗ S') :=
        ((isOdd_iff_anticentralize S).1 hoS).centralize_tensor
          ((isOdd_iff_anticentralize S').1 hoS')
      rw [finrank_hom_simple_simple ℂ (𝟙_ M) (S ⊗ S'),
        finrank_hom_simple_simple ℂ (ι.obj (SVec.oddLine ℂ)) (S ⊗ S')]
      rcases hι.nonempty_iso_of_centralize_fermion hs hc.symm with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
      · rw [ite_eq_left ⟨u.symm⟩, ite_eq_right fun ⟨u'⟩ => hι.isEmpty_fermion_iso_unit.false (u' ≪≫ u)]
      · rw [ite_eq_right fun ⟨u'⟩ => hι.isEmpty_fermion_iso_unit.false (u.symm ≪≫ u'.symm),
          ite_eq_left ⟨u.symm⟩]
    refine ⟨1, hone, fun S hS hoS => ?_⟩
    have hs := hss S S hS hS hoS
    obtain ⟨c, hc⟩ := exists_smul_id_eq (AdmitsLocallyFinite.bijective_algebraMap_end ℂ (S ⊗ S))
      (β_ S S).hom
    have hcξ : ξ = c := hι.isInvariant_unique h (Or.inl ⟨S, hS, hoS, hc.symm⟩)
    rw [selfBraidingTrace_of_braiding_eq_smul ℂ hc.symm,
      selfBraidingTrace_of_braiding_eq_smul ℂ hc.symm, ← mul_add, ← Nat.cast_add,
      hone S S hS hS hoS hoS, hcξ, Nat.cast_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one]

/-- **The trace formula for the invariant of a minimal extension of super vector spaces.**
Let `ξ` be the invariant of a minimal extension `(M, ι)` of `sVec` and `ψ` the image of the
fermion.  For every odd object `U`, the traces of the braiding of `U` with itself on the
morphisms from `𝟙` and from `ψ` to `U ⊗ U` add up to `ξ √n`, where `n` is the sum of the
dimensions of these two spaces of morphisms. -/
theorem _root_.CatLib.TensorCategory.IsMinimalExtension.selfBraidingTrace_add_eq_mul_sqrt
    (hι : IsMinimalExtension ι) {ξ : ℂ} (h : IsInvariant ι ξ) {U : M} (hU : IsOdd ι U) :
    selfBraidingTrace ℂ (𝟙_ M) U + selfBraidingTrace ℂ (ι.obj (SVec.oddLine ℂ)) U =
      ξ * ((Real.sqrt ((Module.finrank ℂ (𝟙_ M ⟶ U ⊗ U) +
        Module.finrank ℂ (ι.obj (SVec.oddLine ℂ) ⟶ U ⊗ U) : ℕ) : ℝ) : ℝ) : ℂ) := by
  have := hι.isFusion
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := M)
  have hfin : ∀ Y W : M, Module.Finite ℂ (Y ⟶ W) := fun Y W => AdmitsLocallyFinite.finite_hom Y W
  obtain ⟨N, hN, hτ⟩ := hι.exists_finrank_selfBraidingTrace_of_simple h
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := M)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose U
  have hoS : ∀ a, IsOdd ι (S a) := fun a =>
    (hU.of_iso e).of_retract ⟨b.ι a, b.π a, bicone_ι_π_self b a⟩
  rw [selfBraidingTrace_congr ℂ (Iso.refl (𝟙_ M)) e,
    selfBraidingTrace_congr ℂ (Iso.refl (ι.obj (SVec.oddLine ℂ))) e,
    (Linear.homCongr ℂ (Iso.refl (𝟙_ M)) (e ⊗ᵢ e)).finrank_eq,
    (Linear.homCongr ℂ (Iso.refl (ι.obj (SVec.oddLine ℂ))) (e ⊗ᵢ e)).finrank_eq,
    selfBraidingTrace_of_isBilimit ℂ b hb, selfBraidingTrace_of_isBilimit ℂ b hb,
    finrank_hom_tensor_of_isBilimit ℂ b hb, finrank_hom_tensor_of_isBilimit ℂ b hb,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∑ a, (selfBraidingTrace ℂ (𝟙_ M) (S a) +
      selfBraidingTrace ℂ (ι.obj (SVec.oddLine ℂ)) (S a)) =
      (n : ℂ) * (ξ * ((Real.sqrt (N : ℝ) : ℝ) : ℂ)) := by
    rw [Finset.sum_congr rfl fun a _ => hτ (S a) (hS a) (hoS a), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ a, (∑ c, Module.finrank ℂ (𝟙_ M ⟶ S a ⊗ S c) +
      ∑ c, Module.finrank ℂ (ι.obj (SVec.oddLine ℂ) ⟶ S a ⊗ S c)) = n * n * N := by
    have h3 : ∀ a, ∑ c, Module.finrank ℂ (𝟙_ M ⟶ S a ⊗ S c) +
        ∑ c, Module.finrank ℂ (ι.obj (SVec.oddLine ℂ) ⟶ S a ⊗ S c) = n * N := by
      intro a
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun c _ => hN (S a) (S c) (hS a) (hS c) (hoS a) (hoS c),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_assoc]
  rw [h1, h2]
  have h4 : Real.sqrt ((n * n * N : ℕ) : ℝ) = (n : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n)
      (Nat.cast_nonneg n)), Real.sqrt_mul_self (Nat.cast_nonneg n)]
  rw [h4, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

end Sixteen

end CatLib.TensorCategory
