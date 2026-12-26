/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proofs of quasitriangularity, factorizability, the description of the centre and the criterion
for ribbon elements of the Drinfeld double.
-/
public import CatLib.HopfAlgebra.DrinfeldDoubleInclusion.Centre
public import CatLib.HopfAlgebra.Modulus.Theorems
public import CatLib.HopfAlgebra.DoubleKauffmanRadford
public import CatLib.HopfAlgebra.FactorizableFirstLeg

@[expose] public section
/-! # The Drinfeld double: proofs -/

universe u

open TensorProduct

namespace Hopf.DrinfeldDouble

open CategoryTheory MonoidalCategory MonoidalOpposite

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The criterion of Kauffman and Radford for ribbon elements of the double.

Route: the distinguished elements and the formula for `S⁴` are
`Hopf.exists_radford_antipode_iterate_four_proved`; `u S(u)⁻¹ = α g` comes from factorizability
and the integral of the double (`Hopf.DrinfeldDouble.drinfeldElement_mul_inverse_antipode_eq`);
the equivalence is `Hopf.DrinfeldDouble.exists_isRibbonElement_iff_exists_sqrt`, through the
pivotal group-like elements, with no use of quasi-ribbon elements. -/
theorem exists_isRibbonElement_iff_proved :
    ∃ (α : H →ₐ[k] k) (g : Hˣ),
      IsDistinguishedCharacter k α ∧
      (∀ α' : H →ₐ[k] k, IsDistinguishedCharacter k α' → α' = α) ∧
      IsRightDistinguishedGroupLike k (g : H) ∧
      (∀ a : H, IsRightDistinguishedGroupLike k a → a = g) ∧
      (∀ h : H, (HopfAlgebra.antipode k)^[4] h =
        g * hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k)
          (hitLeft k α.toLinearMap h) * (↑g⁻¹ : H)) ∧
      ((∃ v : DrinfeldDouble k H, IsRibbonElement k (rMatrix k H) v) ↔
        ∃ (l : Hˣ) (β : H →ₐ[k] k),
          IsGroupLikeElem k (l : H) ∧ (l : H) * l = g ∧
          WithConv.toConv β.toLinearMap * WithConv.toConv β.toLinearMap =
            WithConv.toConv α.toLinearMap ∧
          ∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) =
            l * hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k)
              (hitLeft k β.toLinearMap h) * (↑l⁻¹ : H)) := by
  obtain ⟨α, g, g', hα, hαu, hg, hgu, -, -, -, -, hS⟩ :=
    exists_radford_antipode_iterate_four_proved (k := k) (H := H)
  have hinv : ∀ l : Hˣ, IsGroupLikeElem k (l : H) →
      (↑l⁻¹ : H) = HopfAlgebra.antipode k (l : H) :=
    fun l hl => Units.inv_eq_of_mul_eq_one_right hl.mul_antipode_cancel
  refine ⟨α, g, hα, hαu, hg, hgu, fun h => (hS h).2.1, ?_⟩
  rw [exists_isRibbonElement_iff_exists_sqrt hα hg]
  constructor
  · rintro ⟨l, β, hl, h1, h2, h3⟩
    refine ⟨hl.isUnit.unit, β, hl, h1, h2, fun h => ?_⟩
    rw [hinv _ hl]
    exact h3 h
  · rintro ⟨l, β, hl, h1, h2, h3⟩
    exact ⟨l, β, hl, h1, h2, fun h => by rw [← hinv l hl]; exact h3 h⟩

end Hopf.DrinfeldDouble
