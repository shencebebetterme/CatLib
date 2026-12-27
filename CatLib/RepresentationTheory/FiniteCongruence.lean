/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import CatLib.RepresentationTheory.FiniteCoefficients
public import CatLib.RepresentationTheory.OrbitLattice

/-! # Reduction of an image finiteness problem to one congruence subgroup
-/

@[expose] public section
noncomputable section
open Submodule
open scoped Pointwise

variable {G R k V : Type*} [Group G] [CommRing R] [Field k] [Algebra R k]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower R k V]

/-- If a stable finite module admits only finitely many transformations
congruent to the identity, finiteness follows by reduction. -/
theorem MonoidHom.finite_range_of_finite_congruence (ρ : G →* (V ≃ₗ[k] V))
    {L : Submodule R V} [Module.Finite R L] (hs : ∀ g, ρ g '' (L : Set V) = L)
    (r : R) [Finite (R ⧸ Ideal.span {r})]
    (h : (ρ '' {g | ∀ x ∈ L, ∃ y ∈ L, ρ g x - x = r • y}).Finite) :
    (Set.range ρ).Finite := by
  let I := Ideal.span ({r} : Set R)
  let Q := L ⧸ I • (⊤ : Submodule R L)
  have : Finite Q := Module.finite_quotient_smul_top I
  have : Finite (Q ≃ₗ[R ⧸ I] Q) :=
    Finite.of_injective (fun f => (f : Q → Q)) (fun _ _ e => LinearEquiv.ext (congrFun e))
  refine ρ.finite_range_of_finite_ker_image ((ρ.onLattice hs).modIdeal I) ?_
  refine h.subset (Set.image_mono ?_)
  intro g hg x hx
  let u : L := ⟨x,hx⟩
  have e := (ρ.onLattice hs).modIdeal_mk I g u
  rw [show (ρ.onLattice hs).modIdeal I g = 1 from hg] at e
  change (Submodule.Quotient.mk u : Q) = Submodule.Quotient.mk _ at e
  have he := (Submodule.Quotient.eq _).mp e.symm
  unfold I at he
  rw [ideal_span_singleton_smul] at he
  obtain ⟨y,_,hy⟩ := he
  exact ⟨y,y.property,congrArg (fun v : L => (v : V)) hy.symm⟩

/-- Separating linear forms with values in a finite module bound the
integral span of an arbitrary family of vectors. -/
theorem Submodule.fg_span_of_pairing {ι : Type*} [Finite ι] [IsNoetherianRing R]
    {ℓ : ι → V →ₗ[k] k} (hℓ : ∀ v, (∀ i, ℓ i v = 0) → v = 0)
    {A : Submodule R k} (hA : A.FG) {X : Set V} (hX : ∀ x ∈ X, ∀ i, ℓ i x ∈ A) :
    (span R X).FG := by
  let f : V →ₗ[R] (ι → k) := LinearMap.pi fun i => (ℓ i).restrictScalars R
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v h => hℓ v fun i => congrFun h i
  have hpi : (Submodule.pi Set.univ fun _ : ι => A).FG := Submodule.fg_pi fun _ => hA
  have hle : (span R X).map f ≤ Submodule.pi Set.univ fun _ : ι => A := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    exact fun x hx i _ => hX _ hx i
  have := isNoetherian_of_fg_of_noetherian _ hpi
  exact Submodule.fg_of_fg_map_injective f hf (Submodule.FG.of_le_of_isNoetherian hle)

open Submodule Filter

/-- Suppose a spanning set is preserved and its pairings with separating
forms lie in a finitely generated module. If every pairing has finitely
many values on each sufficiently deep congruence class about the starting
vector, a single finite quotient of the lattice suffices. -/
theorem MonoidHom.finite_range_of_local_coefficients [IsNoetherianRing R]
    [Module.Finite k V] (ρ : G →* (V ≃ₗ[k] V))
    {X : Set V} (hX : span k X = ⊤) (hs : ∀ g, ρ g '' X = X)
    {Λ : Set (V →ₗ[k] k)} (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    {A : Submodule R k} (hA : A.FG) (hm : ∀ x ∈ X, ∀ ℓ ∈ Λ, ℓ x ∈ A)
    (r : ℕ → R) (hr : ∀ n, Finite (R ⧸ Ideal.span {r n}))
    (hf : ∀ x ∈ X, ∀ ℓ ∈ Λ, ∀ᶠ n in atTop,
      {z : k | (∃ y ∈ X, ℓ y = z) ∧ ∃ u ∈ A, z - ℓ x = r n • u}.Finite) :
    (Set.range ρ).Finite := by
  obtain ⟨s, hsX, hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).mp
    (hX ▸ Module.Finite.fg_top)
  rw [hX] at hsp
  obtain ⟨F, hFΛ, hF⟩ := exists_finset_separating hΛ
  let forms := fun j : F => (j : V →ₗ[k] k)
  have sep : ∀ v, (∀ j, forms j v = 0) → v = 0 := fun v hv =>
    hF v fun ℓ hℓ => hv ⟨ℓ,hℓ⟩
  have : Module.Finite R (span R X) := Module.Finite.iff_fg.mpr
    (fg_span_of_pairing sep hA fun x hx j => hm _ hx _ (hFΛ j.2))
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i : s => eventually_all.mpr fun j : F =>
    hf i (hsX i.2) j (hFΛ j.2)).exists
  have := hr n
  apply ρ.finite_range_of_finite_congruence (ρ.image_span_eq R hs) (r n)
  refine LinearEquiv.finite_of_finite_coefficients (x := fun i : s => (i : V))
    (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact hsp.symm) sep _
    fun i j => (hn i j).subset ?_
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  have hi := hsX i.2
  obtain ⟨v,hv,he⟩ := hg i (Submodule.subset_span hi)
  have hs' : span R X ≤ A.comap ((forms j).restrictScalars R) :=
    Submodule.span_le.mpr fun x hx => hm _ hx _ (hFΛ j.2)
  refine ⟨⟨_,(hs g) ▸ Set.mem_image_of_mem (ρ g) hi,rfl⟩,forms j v,hs' hv,?_⟩
  change forms j (ρ g i) - forms j i = r n • forms j v
  rw [← map_sub, he]
  exact map_smul ((forms j).restrictScalars R) _ _
