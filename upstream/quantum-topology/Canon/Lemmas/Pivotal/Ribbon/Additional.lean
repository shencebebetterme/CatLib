/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.Pivotal.Ribbon.
-/
module
/-
The trace, dimension and double-braiding pairing of a braided monoidal category with duals and
a twist, through the trace calculus for two-sided duals.
-/
public import Canon.Lemmas.Pivotal.Linear.Additional
public import Canon.Lemmas.Pivotal.Ribbon
public import Canon.Lemmas.Pivotal.Twist.Additional
public import Canon.TensorCat.Ribbon.Additional

@[expose] public section
/-! # Traces in a braided monoidal category with a twist -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Isomorphic objects have the same dimension. -/
theorem ribbonDim_eq_of_iso (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    ribbonDim θ X = ribbonDim θ Y := by
  have h := ribbonTrace_conj θ e (𝟙 X)
  rw [Category.id_comp, Iso.inv_hom_id] at h
  exact h.symm

/-- The trace with respect to `θ` can be computed with any right dual `X'` of `X`, made a left
dual by the braiding and `θ`. -/
theorem ribbonTrace_eq_rightTrace_of_exactPairing (θ : 𝟭 C ≅ 𝟭 C) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    ribbonTrace θ f = @Pivotal.rightTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f := by
  rw [ribbonTrace_eq_rightTrace]
  exact @Pivotal.rightTrace_eq_of_matesAgree C _ _ X Xᘁ X' _ (twistedPairing θ X) _
    (Pivotal.twistedSwap X X' (θ.app X))
    (Pivotal.matesAgree_twistedSwap X Xᘁ X X' (θ.app X) (θ.app X) (𝟙 X) (by simp)) f

/-- For a twist `θ`, the trace of a tensor product of endomorphisms is the product of the
traces. -/
theorem ribbonTrace_tensorHom {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X Y : C} (f : X ⟶ X)
    (g : Y ⟶ Y) : ribbonTrace θ (f ⊗ₘ g) = ribbonTrace θ f ≫ ribbonTrace θ g := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ Y
  rw [ribbonTrace_eq_rightTrace_tensor hθ, ribbonTrace_eq_rightTrace, ribbonTrace_eq_rightTrace,
    Pivotal.rightTrace_tensorHom X Xᘁ Y Yᘁ f g]

/-- For a twist `θ`, the dimension is multiplicative: `dim (X ⊗ Y) = dim X ∘ dim Y`. -/
theorem ribbonDim_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    ribbonDim θ (X ⊗ Y) = ribbonDim θ X ≫ ribbonDim θ Y := by
  dsimp only [ribbonDim]
  rw [← ribbonTrace_tensorHom hθ, id_tensorHom_id]

/-- The trace of the double braiding is symmetric: `s_{X,Y} = s_{Y,X}`. -/
theorem sPairing_symm (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) : sPairing θ X Y = sPairing θ Y X := by
  dsimp only [sPairing]
  rw [ribbonTrace_comm]

/-- The double braiding with the unit object is trivial: `s_{X,𝟙} = dim X`. -/
theorem sPairing_unit_right (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    sPairing θ X (𝟙_ C) = ribbonDim θ X := by
  have h : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 (X ⊗ 𝟙_ C) := by simp
  dsimp only [sPairing]
  rw [h]
  exact ribbonDim_eq_of_iso θ (ρ_ X)

/-- For a twist `θ`, `s_{X,Y}` is the trace on `X` of the loop coloured `Y` around `X`. -/
theorem sPairing_eq_ribbonTrace_encircle {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    sPairing θ X Y =
      ribbonTrace θ (@Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) X) :=
  ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ _

/-- For a twist `θ`, a loop coloured `Y ⊗ Z` around `V` (closed with the chosen dual of
`Y ⊗ Z`) is a loop coloured `Z` followed by a loop coloured `Y`. -/
theorem encircle_tensor_twistedPairing {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (Y Z V : C) :
    @Pivotal.encircle C _ _ _ (Y ⊗ Z) (Y ⊗ Z)ᘁ _ (twistedPairing θ (Y ⊗ Z)) V =
      @Pivotal.encircle C _ _ _ Z Zᘁ _ (twistedPairing θ Z) V ≫
        @Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) V := by
  let _ := twistedPairing θ Y
  let _ := twistedPairing θ Z
  rw [← Pivotal.encircle_tensor Y Yᘁ Z Zᘁ V]
  exact @Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ (Y ⊗ Z) (Y ⊗ Z)ᘁ (Zᘁ ⊗ Yᘁ) _
    (twistedPairing θ (Y ⊗ Z)) _ _ (matesAgree_twistedPairing_tensor hθ Y Z) _ _ _

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The trace of zero is zero. -/
theorem ribbonTrace_zero (θ : 𝟭 C ≅ 𝟭 C) (X : C) : ribbonTrace θ (0 : X ⟶ X) = 0 := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_zero _ _

/-- The trace with respect to `θ` commutes with finite sums. -/
theorem ribbonTrace_sum (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    ribbonTrace θ (∑ j ∈ s, f j) = ∑ j ∈ s, ribbonTrace θ (f j) := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_sum _ _ _ _

/-- If `𝟙 X = ∑ j, p j ≫ q j` through objects `Z j`, the trace of `f : X ⟶ X` is the sum of the
traces of the compressions `q j ≫ f ≫ p j`. -/
theorem ribbonTrace_eq_sum_of_decomposition (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J)
    (Z : J → C) (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (f : X ⟶ X) : ribbonTrace θ f = ∑ j ∈ s, ribbonTrace θ (q j ≫ f ≫ p j) := by
  calc
    ribbonTrace θ f = ribbonTrace θ ((∑ j ∈ s, p j ≫ q j) ≫ f) := by
      rw [hpq, Category.id_comp]
    _ = ∑ j ∈ s, ribbonTrace θ (p j ≫ q j ≫ f) := by
      rw [Preadditive.sum_comp, ribbonTrace_sum]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ribbonTrace_comm]
      simp

/-- The dimension is additive over decompositions: if `𝟙 X = ∑ j, p j ≫ q j` through objects
`Z j` with `q j ≫ p j = 𝟙`, then `dim X = ∑ j, dim (Z j)`. -/
theorem ribbonDim_eq_sum_of_decomposition (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J)
    (Z : J → C) (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (hqp : ∀ j ∈ s, q j ≫ p j = 𝟙 (Z j)) : ribbonDim θ X = ∑ j ∈ s, ribbonDim θ (Z j) := by
  dsimp only [ribbonDim]
  rw [ribbonTrace_eq_sum_of_decomposition θ s Z p q hpq]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Category.id_comp, hqp j hj]

end Preadditive

section Linear

variable {k : Type*} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The multiplicativity of the double-braiding traces (EGNO (8.49)) for arbitrary objects:
if every endomorphism of `V` is a scalar multiple of the identity, then
`s_{V,Y ⊗ Z} · dim V = s_{V,Y} · s_{V,Z}`. -/
theorem sPairing_tensor_comp_ribbonDim {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : C)
    (hV : ∀ f : V ⟶ V, ∃ c : k, f = c • 𝟙 V) (Y Z : C) :
    sPairing θ V (Y ⊗ Z) ≫ ribbonDim θ V = sPairing θ V Y ≫ sPairing θ V Z := by
  obtain ⟨a, ha⟩ := hV (@Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) V)
  obtain ⟨b, hb⟩ := hV (@Pivotal.encircle C _ _ _ Z Zᘁ _ (twistedPairing θ Z) V)
  have hY : sPairing θ V Y = a • ribbonDim θ V := by
    rw [sPairing_eq_ribbonTrace_encircle hθ, ha, ribbonTrace_smul]; rfl
  have hZ : sPairing θ V Z = b • ribbonDim θ V := by
    rw [sPairing_eq_ribbonTrace_encircle hθ, hb, ribbonTrace_smul]; rfl
  have hYZ : sPairing θ V (Y ⊗ Z) = (b * a) • ribbonDim θ V := by
    rw [sPairing_eq_ribbonTrace_encircle hθ, encircle_tensor_twistedPairing hθ, ha, hb,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ribbonTrace_smul]
    rfl
  rw [hY, hZ, hYZ, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

end Linear

end TensorCat
