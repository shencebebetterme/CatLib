/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Set.Finite.Lattice

/-! # Finiteness from matrix coefficients and finite quotients
-/

@[expose] public section
noncomputable section
open Submodule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A finite-dimensional vector space admits a finite separating subfamily
of every separating family of linear forms. -/
theorem Submodule.exists_finset_separating [Module.Finite k V] {Λ : Set (V →ₗ[k] k)}
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0) :
    ∃ F : Finset (V →ₗ[k] k), ↑F ⊆ Λ ∧ ∀ v, (∀ ℓ ∈ F, ℓ v = 0) → v = 0 := by
  have hfg : (Submodule.span k Λ).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFΛ, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Λ).1 hfg
  refine ⟨F, hFΛ, fun v hv => hΛ v fun ℓ hℓ => ?_⟩
  have hmem : ℓ ∈ Submodule.span k (F : Set (V →ₗ[k] k)) := hF ▸ Submodule.subset_span hℓ
  exact Submodule.span_induction (p := fun φ _ => φ v = 0) (fun φ hφ => hv φ hφ) (by simp)
    (fun φ ψ _ _ h1 h2 => by simp [h1, h2]) (fun c φ _ h => by simp [h]) hmem


/-- A finite family of probes on a finite spanning set detects finiteness. -/
theorem LinearEquiv.finite_of_finite_coefficients
    {ι κ : Type*} [Finite ι] [Finite κ] {x : ι → V} (hx : span k (Set.range x) = ⊤)
    {ℓ : κ → V →ₗ[k] k} (hℓ : ∀ v, (∀ j, ℓ j v = 0) → v = 0)
    (S : Set (V ≃ₗ[k] V))
    (h : ∀ i j, ((fun g : V ≃ₗ[k] V => ℓ j (g (x i))) '' S).Finite) :
    S.Finite := by
  let f := fun (g : V ≃ₗ[k] V) (i : ι) (j : κ) => ℓ j (g (x i))
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi (fun i => Set.Finite.pi (fun j => h i j))).subset ?_
    rintro _ ⟨g,hg,rfl⟩ i - j -
    exact ⟨g,hg,rfl⟩
  · intro g _ g' _ e
    apply LinearEquiv.toLinearMap_injective
    refine LinearMap.ext_on_range hx fun i => ?_
    apply sub_eq_zero.mp
    refine hℓ _ fun j => ?_
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun (congrFun e i) j)

/-- A set of automorphisms is finite if every matrix coefficient on
spanning and separating sets has finite range. -/
theorem LinearEquiv.finite_of_finite_coefficients_on [Module.Finite k V]
    {X : Set V} (hX : span k X = ⊤) {Λ : Set (V →ₗ[k] k)}
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (S : Set (V ≃ₗ[k] V))
    (h : ∀ x ∈ X, ∀ ℓ ∈ Λ, ((fun g : V ≃ₗ[k] V => ℓ (g x)) '' S).Finite) :
    S.Finite := by
  obtain ⟨s, hsX, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).mp
    (hX ▸ Module.Finite.fg_top)
  rw [hX] at hs
  obtain ⟨F, hFΛ, hF⟩ := exists_finset_separating hΛ
  exact LinearEquiv.finite_of_finite_coefficients (x := fun i : s => (i : V))
    (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact hs.symm)
    (ℓ := fun j : F => (j : V →ₗ[k] k)) (fun v hv => hF v fun ℓ hℓ => hv ⟨ℓ,hℓ⟩) S
    (fun i j => h i (hsX i.2) j (hFΛ j.2))

/-- A finite quotient of the acting group reduces an image finiteness
problem to the kernel of the quotient action. -/
theorem MonoidHom.finite_range_of_finite_ker_image {G H K : Type*}
    [Group G] [Group H] [Group K] [Finite K] (ρ : G →* H) (π : G →* K)
    (h : (ρ '' (π.ker : Set G)).Finite) :
    (Set.range ρ).Finite := by
  let t : Set K := Set.range π
  have : Finite t := inferInstance
  choose g hg using fun x : t => x.property
  refine ((Set.finite_range (fun x : t => ρ (g x))).image2 (· * ·) h).subset ?_
  rintro _ ⟨a,rfl⟩
  let x : t := ⟨π a, a, rfl⟩
  refine ⟨_, ⟨x,rfl⟩, _, ⟨(g x)⁻¹ * a, ?_, rfl⟩, ?_⟩
  · change (g x)⁻¹ * a ∈ π.ker
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg]
    exact inv_mul_cancel (π a)
  · simp [map_mul]
