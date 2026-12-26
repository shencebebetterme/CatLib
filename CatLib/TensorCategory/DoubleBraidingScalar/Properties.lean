/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.DoubleBraidingScalar.
-/
module
/-
Double braidings that are scalar multiples of the identity.
-/
public import CatLib.TensorCategory.DoubleBraidingScalar
public import CatLib.TensorCategory.HasFusionRules

@[expose] public section
open CatLib
/-! # Scalar double braidings -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe w v u t

namespace RealisesFusionRules

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C] {ι : Type t} [Zero ι]
  {N : ι → ι → ι → ℕ} {L : ι → C}

/-- In a braided fusion category that realises the fusion rules `N`, let `z` be a label whose
products `L z ⊗ L a` are all simple.  Then the double braiding of `L z` with each `L a` is a
scalar `m a`, the scalar of the unit label is `1`, and `m c = m a * m b` whenever the label
`c` occurs in the product of `a` and `b`. -/
theorem exists_doubleBraiding_eq_smul (h : RealisesFusionRules k N L) (z : ι)
    (hz : ∀ a, Simple (L z ⊗ L a)) :
    ∃ m : ι → k,
      (∀ a, (β_ (L z) (L a)).hom ≫ (β_ (L a) (L z)).hom = m a • 𝟙 (L z ⊗ L a)) ∧
        m 0 = 1 ∧ ∀ a b c, N a b c ≠ 0 → m c = m a * m b := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsLocallyFinite.hasKernels k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have hex : ∀ a, ∃ c : k, c • 𝟙 (L z ⊗ L a) = (β_ (L z) (L a)).hom ≫ (β_ (L a) (L z)).hom :=
    fun a => have := hz a; endomorphism_simple_eq_smul_id k _
  choose m hm using hex
  have hinj : ∀ a (x y : k), x • 𝟙 (L z ⊗ L a) = y • 𝟙 (L z ⊗ L a) → x = y := by
    intro a x y hxy
    have := hz a
    by_contra hne
    have h0 : (x - y) • 𝟙 (L z ⊗ L a) = 0 := by rw [sub_smul, hxy, sub_self]
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact hne (sub_eq_zero.1 h1)
    · exact id_nonzero _ h1
  refine ⟨m, fun a => (hm a).symm, ?_, fun a b c hc => ?_⟩
  · obtain ⟨e⟩ := h.unit_iso
    have h1 : Centralizes (L z) (L 0) := (Centralizes.unit_right (L z)).of_iso_right e.symm
    refine hinj 0 _ _ ?_
    rw [hm 0, one_smul]
    exact h1
  · obtain ⟨n, c', b', ⟨hb⟩, ⟨e⟩, hcount⟩ := h.exists_bicone a b
    have hj : ∃ j, c' j = c := by
      by_contra hne
      have : IsEmpty {j // c' j = c} := ⟨fun j => hne ⟨j.1, j.2⟩⟩
      exact hc ((hcount c).symm.trans (Nat.card_of_isEmpty))
    obtain ⟨j, rfl⟩ := hj
    have r : Retract (L (c' j)) (L a ⊗ L b) :=
      ⟨b'.ι j ≫ e.inv, e.hom ≫ b'.π j, by simp⟩
    exact hinj _ _ _ ((hm (c' j)).trans (doubleBraiding_of_retract_of_smul r
      (doubleBraiding_tensor_right_of_smul (hm a).symm (hm b).symm)))

end RealisesFusionRules

end CatLib.TensorCategory
