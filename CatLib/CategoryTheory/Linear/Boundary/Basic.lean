/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R715.
-/
module

public import CatLib.RingTheory.Frobenius.Trace
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Ideal.Span

/-! # Boundary conditions in an open–closed field theory

Moore–Segal, §2.2. The commutative algebra of closed states is specified
by its Frobenius trace. Open states are the morphisms of a linear category.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Module
universe u v w
variable {k : Type*} [Field k] {C : Type w} [CommRing C] [Algebra k C]
  [FiniteDimensional k C] {θC : C →ₗ[k] k}

/-- In a commutative algebra a Frobenius trace gives a nondegenerate pairing. -/
theorem LinearMap.IsFrobeniusTrace.nondegenerate (h : θC.IsFrobeniusTrace) (c : C)
    (hc : ∀ c', θC (c * c') = 0) : c = 0 := by
  apply Ideal.span_singleton_eq_bot.mp
  refine h _ fun y hy => ?_
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [mul_comm]
  exact hc d

namespace CatLib

/-- Boundary traces, central closed-state action, its adjoint and the Cardy identity. -/
structure BoundaryTheory (θC : C →ₗ[k] k) (B : Type u) [Category.{v} B] [Preadditive B]
    [Linear k B] where
  /-- The open traces. -/
  θ : ∀ a : B, (a ⟶ a) →ₗ[k] k
  /-- The closed-to-open maps. -/
  ι : ∀ a : B, C →ₗ[k] (a ⟶ a)
  /-- The open-to-closed maps. -/
  adj : ∀ a : B, (a ⟶ a) →ₗ[k] C
  /-- Nondegeneracy of the closed form. -/
  bulk : θC.IsFrobeniusTrace
  /-- Morphism spaces are finite-dimensional. -/
  finite : ∀ a b : B, FiniteDimensional k (a ⟶ b)
  /-- The trace is cyclic. -/
  cyclic : ∀ (a b : B) (ψ : a ⟶ b) (φ : b ⟶ a), θ a (ψ ≫ φ) = θ b (φ ≫ ψ)
  /-- The pairing of `a ⟶ b` and `b ⟶ a` is nondegenerate. -/
  nondegenerate : ∀ (a b : B) (ψ : a ⟶ b), (∀ φ : b ⟶ a, θ a (ψ ≫ φ) = 0) → ψ = 0
  /-- `ι` is unital. -/
  map_one : ∀ a, ι a 1 = 𝟙 a
  /-- `ι` is multiplicative. -/
  map_mul : ∀ a c d, ι a (c * d) = ι a c ≫ ι a d
  /-- `ι` is central. -/
  central : ∀ (a b : B) (c : C) (ψ : a ⟶ b), ι a c ≫ ψ = ψ ≫ ι b c
  /-- `adj` is adjoint to `ι`. -/
  adjoint : ∀ a ψ c, θC (adj a ψ * c) = θ a (ψ ≫ ι a c)
  /-- The Cardy identity. -/
  cardy : ∀ (a b : B) (n : ℕ) (ψ : Basis (Fin n) k (a ⟶ b)) (ψ' : Basis (Fin n) k (b ⟶ a)),
    (∀ ν μ, θ b (ψ' ν ≫ ψ μ) = if μ = ν then 1 else 0) →
    ∀ χ : a ⟶ a, ∑ μ, ψ' μ ≫ χ ≫ ψ μ = ι b (adj a χ)

namespace BoundaryTheory
variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] (H : BoundaryTheory θC B)

/-- The unital algebra homomorphism to the endomorphisms of a boundary object. -/
def toEnd (a : B) : C →ₐ[k] End a :=
  AlgHom.ofLinearMap (End.linearEquiv.symm.toLinearMap ∘ₗ H.ι a)
    (End.ext (H.map_one a)) fun c d => End.ext (by
      change H.ι a (c * d) = H.ι a d ≫ H.ι a c
      rw [mul_comm, H.map_mul])

/-- `T` is the restriction of `T'` along `F`: the traces and the closed-to-open maps of `T'`
restrict to those of `T`.

See more: moore-segal-dbranes-ktheory-2d-tft p.13 -/
def IsRestriction (T : BoundaryTheory θC B) {B' : Type u} [Category.{v} B'] [Preadditive B']
    [Linear k B'] (T' : BoundaryTheory θC B') (F : B ⥤ B') : Prop :=
  (∀ (a : B) (ψ : a ⟶ a), T'.θ (F.obj a) (F.map ψ) = T.θ a ψ) ∧
    ∀ (a : B) (c : C), T'.ι (F.obj a) c = F.map (T.ι a c)

/-- The category of boundary conditions of `T` is maximal: it has a zero object, finite direct
sums and split idempotents, and whenever it is a full subcategory of the boundary category of
another theory with the same closed algebra which restricts to it, every object of the larger
category is isomorphic to one of the smaller.

See more: moore-segal-dbranes-ktheory-2d-tft p.28, moore-segal-dbranes-ktheory-2d-tft p.13
Convention: the source's maximal category is read as additive, idempotent complete and without proper enlargement; enlargements are taken in the same universes and full subcategories as fully faithful linear functors. -/
structure IsMaximal (T : BoundaryTheory θC B) : Prop where
  /-- There are finite direct sums. -/
  hasFiniteBiproducts : HasFiniteBiproducts B
  /-- Idempotents split. -/
  isIdempotentComplete : IsIdempotentComplete B
  /-- There is no proper enlargement. -/
  essSurj_of_isRestriction : ∀ (B' : Type u) [Category.{v} B'] [Preadditive B'] [Linear k B']
    (T' : BoundaryTheory θC B') (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful],
    T.IsRestriction T' F → F.EssSurj

include H

/-- The closed form is nondegenerate. -/
theorem bulk_nondegenerate : ∀ c, (∀ c', θC (c * c') = 0) → c = 0 := H.bulk.nondegenerate

/-- Every nonzero boundary object has an endomorphism with nonzero trace. -/
theorem exists_trace_ne_zero {a : B} (ha : 𝟙 a ≠ 0) : ∃ ξ, H.θ a ξ ≠ 0 := by
  by_contra! hn
  exact ha (H.nondegenerate a a _ fun _ => hn _)

/-- A basis of `a ⟶ b` has a dual family in `b ⟶ a`, which computes its coordinates. -/
theorem exists_dual_basis (a b : B) :
    ∃ (n : ℕ) (ψ : Basis (Fin n) k (a ⟶ b)) (ψ' : Basis (Fin n) k (b ⟶ a)),
      (∀ ν μ, H.θ b (ψ' ν ≫ ψ μ) = if μ = ν then 1 else 0) ∧
        ∀ η μ, ψ.repr η μ = H.θ b (ψ' μ ≫ η) := by
  have := H.finite a b
  have := H.finite b a
  let P : ∀ x y : B, (y ⟶ x) →ₗ[k] Dual k (x ⟶ y) := fun x y =>
    (Linear.comp (S := k) y x y).compr₂ (H.θ y)
  have hP : ∀ x y, Function.Injective (P x y) := fun x y =>
    (injective_iff_map_eq_zero _).2 fun φ hφ =>
      H.nondegenerate y x φ fun ψ => by simpa [P] using LinearMap.congr_fun hφ ψ
  have hle : ∀ x y : B, finrank k (y ⟶ x) ≤ finrank k (x ⟶ y) := fun x y => by
    have := H.finite x y
    have := H.finite y x
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective (hP x y)
  have hs : Function.Surjective (P a b) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; exact le_antisymm (hle a b) (hle b a))).1 (hP a b)
  let ψ := Module.finBasis k (a ⟶ b)
  let e := LinearEquiv.ofBijective (P a b) ⟨hP _ _, hs⟩
  let ψ' := ψ.dualBasis.map e.symm
  have hr : ∀ η μ, ψ.repr η μ = H.θ b (ψ' μ ≫ η) := fun η μ => by
    change ψ.repr η μ = e (e.symm (ψ.dualBasis μ)) η
    rw [LinearEquiv.apply_symm_apply, Basis.dualBasis_apply]
  refine ⟨_, ψ, ψ', fun ν μ => ?_, hr⟩
  rw [← hr, Basis.repr_self, Finsupp.single_apply]

/-- The trace of `η ↦ χ ≫ η ≫ ξ` on `a ⟶ b` is the bulk pairing of the adjoints of `χ` and
`ξ`. -/
theorem trace_comp_comp (a b : B) (χ : a ⟶ a) (ξ : b ⟶ b) :
    LinearMap.trace k (a ⟶ b) (Linear.leftComp k b χ ∘ₗ Linear.rightComp k a ξ) =
      θC (H.adj b ξ * H.adj a χ) := by
  obtain ⟨n, ψ, ψ', hd, hr⟩ := H.exists_dual_basis a b
  rw [LinearMap.trace_eq_matrix_trace k ψ, Matrix.trace, H.adjoint, ← H.cardy a b n ψ ψ' hd χ,
    Preadditive.comp_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [H.cyclic b b ξ, Matrix.diag_apply, LinearMap.toMatrix_apply, hr]
  simp [Category.assoc]

end BoundaryTheory
end CatLib
