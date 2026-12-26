/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.SimplicialSet.EdgeExtension.Basic

@[expose] public section
/-! # Strongly final vertices and vertices that are final over a map -/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X Z S : SSet.{u}}

/-- A vertex `x` is *strongly final* if every map `∂Δ[n] ⟶ X`, `n ≥ 1`, that sends the last
vertex to `x` extends over `Δ[n]`. -/
def IsStronglyFinal (x : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
    σ.app _ (boundaryVertex n (Fin.last (n + 1))) = x → ∃ τ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ τ = σ

/-- A vertex `z` is *final over* `π : Z ⟶ S` if every map `∂Δ[n] ⟶ Z`, `n ≥ 1`, that sends the
last vertex to `z` extends over `Δ[n]`, lifting any given extension of its image in `S`. -/
def IsFinalOver (π : Z ⟶ S) (z : Z _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (τ : Δ[n + 1] ⟶ S),
    σ ≫ π = ∂Δ[n + 1].ι ≫ τ → σ.app _ (boundaryVertex n (Fin.last (n + 1))) = z →
      ∃ l : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ l = σ ∧ l ≫ π = τ

/-- A map given on a simplicial subset with all the vertices extends over a given map to the
base, when the last vertex of every nondegenerate simplex outside the subset goes to a vertex
that is final over the base. -/
theorem IsFinalOver.exists_extension {π : Z ⟶ S} {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ Z) (v : B ⟶ S)
    (hfv : f ≫ π = A.ι ≫ v)
    (hf : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      IsFinalOver π
        (f.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩)) :
    ∃ F : B ⟶ Z, A.ι ≫ F = f ∧ F ≫ π = v :=
  SSet.EdgeExtension.exists_lift_of_boundaries π hA f v hfv fun n b hb hbA a ha hvert =>
    hf n b hb hbA n a _ ha (hvert _)

end InfinityCat
