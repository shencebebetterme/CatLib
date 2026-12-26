/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarNorm
public import Mathlib.Analysis.Seminorm

@[expose] public section
open CatLib
/-! # Semisimple C*-categories by objects with scalar endomorphisms -/

universe v u

open CategoryTheory CategoryTheory.Limits Filter Topology

namespace CatLib.TensorCategory

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D] [DaggerLinear D]

variable (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
  (hdec : ∀ X : D, ∃ (n : ℕ) (S : Fin n → D) (b : Bicone S),
    (∀ i, Function.Bijective (algebraMap ℂ (End (S i)))) ∧ Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt))

include hproper hdec

omit hproper hdec

/-- A semisimple locally finite category with the two positivity laws has complete seminorms,
definite, submultiplicative and with the C*-identity. -/
theorem exists_cstarSeminorm [AdmitsLocallyFinite ℂ D] [HasSimpleBiproducts D] [PositiveDagger D] :
    ∃ N : ∀ X Y : D, Seminorm ℂ (X ⟶ Y),
      (∀ (X Y : D) (f : X ⟶ Y), N X Y f = 0 → f = 0) ∧
        (∀ (X Y : D) (u : ℕ → (X ⟶ Y)),
          (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
            ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0)) ∧
        (∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
        ∀ (X Y : D) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2 := by
  obtain ⟨N, hnn, hdef, hadd, hsmul, hmul, -, hstar, hcomp⟩ := exists_cstarNorm (D := D)
  refine ⟨fun X Y => Seminorm.of (N X Y) (hadd X Y) (hsmul X Y), fun X Y f => (hdef X Y f).1,
    fun X Y u hu => ?_, hmul, hstar⟩
  obtain ⟨f, hf⟩ := hcomp X Y u hu
  refine ⟨f, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n₀, h⟩ := hf ε hε
  exact ⟨n₀, fun n hn => by
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.2 ⟨lt_of_lt_of_le (neg_neg_of_pos hε) (hnn X Y _), h n hn⟩⟩

end CatLib.TensorCategory
