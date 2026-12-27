/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R715.
-/
module

public import CatLib.CategoryTheory.Linear.Boundary.Extension
public import CatLib.CategoryTheory.Linear.Boundary.Supported
public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms
public import CatLib.CategoryTheory.Semisimple.SchurBundles

/-! # Boundary conditions as vector bundles

Moore–Segal, Theorems 2 and 3. For split bulk, the Cardy identity supplies
a resolution of every identity through any choice of simple supported objects.
Maximality ensures that such a choice exists over an algebraically closed field.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory Limits Module Frobenius
universe v
variable {k : Type} [Field k] {B : Type*} [Category.{v} B] [Preadditive B] [Linear k B]

theorem HasScalarEnd.iff_nonempty_algEquiv (a : B) :
    HasScalarEnd k a ↔ Nonempty (End a ≃ₐ[k] k) := by
  rw [HasScalarEnd.iff_bijective]
  constructor
  · exact fun h => ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End a)) h).symm⟩
  · rintro ⟨e⟩
    have h : ⇑(algebraMap k (End a)) = ⇑e.symm := by
      funext c
      exact (e.symm.commutes c).symm
    rw [h]
    exact e.symm.bijective

namespace BoundaryTheory
variable {C : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C]
  {θC : C →ₗ[k] k} (H : BoundaryTheory θC B)
  {X : Type*} [DecidableEq X] (φ : C ≃ₐ[k] (X → k))

include H in
/-- Cardy resolves each point projection on an arbitrary object through any
nonzero boundary object supported at that point. -/
theorem factors_point {i : X} {s : B} (hs : H.ι s (φ.symm (Pi.single i 1)) = 𝟙 s)
    (hs0 : 𝟙 s ≠ 0) (Z : B) :
    ∃ (n : ℕ) (p : Fin n → (Z ⟶ s)) (q : Fin n → (s ⟶ Z)),
      ∑ t, p t ≫ q t = H.ι Z (φ.symm (Pi.single i 1)) := by
  obtain ⟨ξ, hξ⟩ := H.exists_trace_ne_zero hs0
  let χ := (θC (φ.symm (Pi.single i 1)) / H.θ s ξ) • ξ
  have hx : H.adj s χ = φ.symm (Pi.single i 1) := by
    have hw := weight_ne_zero φ H.bulk_nondegenerate i
    unfold χ
    rw [H.adj_eq_smul φ hs, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hξ, div_self hw, one_smul]
  obtain ⟨n, ψ, ψ', hd, _⟩ := H.exists_dual_basis s Z
  refine ⟨n, fun t => ψ' t ≫ χ, ψ, ?_⟩
  simpa only [Category.assoc, hx] using H.cardy s Z n ψ ψ' hd χ

/-- One scalar object per point is a family of Schur generators. -/
def generators [Fintype X] (S : X → B)
    (hs : ∀ i, H.ι (S i) (φ.symm (Pi.single i 1)) = 𝟙 (S i)) (h : ∀ i, HasScalarEnd k (S i)) :
    SchurGenerators k X B where
  obj := S
  scalars i := (h i).bijective_algebraMap
  orthogonal {i j} hij := H.eq_zero_of_ne φ hij (hs i) (hs j)
  generate Z := by
    choose n p q hsum using fun i => H.factors_point φ (hs i) (h i).id_ne_zero Z
    let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
    refine ⟨_, fun t => (e t).1, fun t => p _ (e t).2, fun t => q _ (e t).2, ?_⟩
    refine (Equiv.sum_comp e (fun t => p _ t.2 ≫ q _ t.2)).trans ?_
    rw [Fintype.sum_sigma]
    simp only [hsum, H.sum_point φ]

variable [IsAlgClosed k] [IsSemisimpleRing C]

/-- The Moore–Segal classification. The functor takes the open state space from
each chosen boundary to the given object. Its inverse sums the corresponding
numbers of copies of the chosen boundaries.

See more: moore-segal-dbranes-ktheory-2d-tft p.28 -/
theorem equivalence_vectorBundles (hH : H.IsMaximal) :
    (∃ S : Points C → B, ∀ x,
        H.toEnd (S x) x.val = 1 ∧ Nonempty (End (S x) ≃ₐ[k] k)) ∧
      ∀ S : Points C → B,
        (∀ x, H.toEnd (S x) x.val = 1 ∧ Nonempty (End (S x) ≃ₐ[k] k)) →
          ∃ E : B ≌ (Points C → FGModuleCat.{v} k),
            E.functor = homFamilyFunctor S (fun i => H.finite (S i)) ∧
            (∀ x, (E.functor ⋙ Pi.eval _ x).Additive ∧ (E.functor ⋙ Pi.eval _ x).Linear k) ∧
            (haveI := hH.hasFiniteBiproducts
            haveI := (exists_points_product k C).1
            ∀ (W : Points C → FGModuleCat.{v} k) (n : Points C → ℕ),
              (∀ x, Basis (Fin (n x)) k (W x)) →
                Nonempty (E.inverse.obj W ≅ ⨁ fun p : Σ x, Fin (n x) => S p.1)) := by
  classical
  obtain ⟨_, e, he⟩ := exists_points_product k C
  have := hH.isIdempotentComplete
  have := hH.hasFiniteBiproducts
  have := Fintype.ofFinite (Points C)
  constructor
  · choose S hS using fun i => H.exists_simple_of_ne_zero e (hH.support e i).choose_spec
    refine ⟨S, fun i => ⟨End.ext ?_, (HasScalarEnd.iff_nonempty_algEquiv _).mp
      (.of_exists_smul (hS i).2.1 (hS i).2.2)⟩⟩
    rw [← he i]
    exact (hS i).1
  · intro S hS
    have hs (i) : H.ι (S i) (e.symm (Pi.single i 1)) = 𝟙 (S i) := by
      rw [he i]
      exact congrArg End.asHom (hS i).1
    let d := H.generators e S hs fun i => (HasScalarEnd.iff_nonempty_algEquiv _).mpr (hS i).2
    exact ⟨d.bundle.asEquivalence, rfl, fun i => ⟨d.additive_bundle i, d.linear_bundle i⟩,
      d.inverse_bundle_obj⟩

end BoundaryTheory
end CatLib
