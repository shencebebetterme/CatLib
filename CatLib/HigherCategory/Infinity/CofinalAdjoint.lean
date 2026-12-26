/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.RightAnodyne
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

@[expose] public section
/-! # Right adjoints are cofinal -/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Factorization

variable {S T X B : SSet.{u}}

/-- Let `ρ : T ⟶ B` have a section `i` and a homotopy `K` from `ρ ≫ i` to the identity of `T`
that lies over `B`.  Then, for every `q : X ⟶ B`, composition with `i` is a retraction of the
restriction map `Map_B(B, X) ⟶ Map_B(T, X)` and a homotopy inverse of it. -/
theorem restrict_comp_precomp_of_section (ρ : T ⟶ B) (i : B ⟶ T) (hi : i ≫ ρ = 𝟙 B)
    (K : T ⊗ Δ[1] ⟶ T) (k₀ : ι₀ ≫ K = ρ ≫ i) (k₁ : ι₁ ≫ K = 𝟙 T)
    (hK : K ≫ ρ = fst _ _ ≫ ρ) (q : X ⟶ B) :
    mapOver.restrict ρ q ≫ mapOver.precomp i hi q = 𝟙 _ ∧
      Nonempty (Homotopy (mapOver.precomp i hi q ≫ mapOver.restrict ρ q) (𝟙 _)) := by
  constructor
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_restrict_ev, ← comp_whiskerRight_assoc, hi,
      id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · let N := mapOver ρ q
    let c : T ⊗ (N ⊗ Δ[1]) ⟶ (T ⊗ Δ[1]) ⊗ N :=
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
    have hc₀ : (T ◁ (ι₀ : N ⟶ N ⊗ Δ[1])) ≫ c = (ι₀ : T ⟶ T ⊗ Δ[1]) ▷ N := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [c]
      · simp [c]
    have hc₁ : (T ◁ (ι₁ : N ⟶ N ⊗ Δ[1])) ≫ c = (ι₁ : T ⟶ T ⊗ Δ[1]) ▷ N := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [c]
      · simp [c]
    let Ψ : T ⊗ (N ⊗ Δ[1]) ⟶ X := c ≫ (K ▷ N) ≫ mapOver.ev ρ q
    have hΨ : Ψ ≫ q = fst _ _ ≫ ρ := by
      change (c ≫ (K ▷ N) ≫ mapOver.ev ρ q) ≫ q = _
      rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, hK,
        lift_fst_assoc, lift_fst_assoc]
    refine ⟨homotopyMk (mapOver.curry ρ q Ψ hΨ) ?_ ?_⟩
    · apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      change _ ≫ c ≫ (K ▷ N) ≫ mapOver.ev ρ q = _
      rw [reassoc_of% hc₀, ← comp_whiskerRight_assoc, k₀, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, mapOver.whiskerLeft_restrict_ev, whisker_exchange_assoc,
        mapOver.whiskerLeft_precomp_ev, comp_whiskerRight, Category.assoc]
    · apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      change _ ≫ c ≫ (K ▷ N) ≫ mapOver.ev ρ q = _
      rw [reassoc_of% hc₁, ← comp_whiskerRight_assoc, k₁, id_whiskerRight, Category.id_comp,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Factorization

end InfinityCat
