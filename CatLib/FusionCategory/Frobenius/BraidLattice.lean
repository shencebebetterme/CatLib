/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:10:05 +08:00
-/
module

public import CatLib.NumberTheory.TraceLattice
public import CatLib.FusionCategory.Frobenius.BraidSpectrum

/-! # Invariant lattices in restrictions of braid representations

These are reductions of Corollary 4.4 of Hexagon 2612.01644v2. The input
is the monochromatic spectrum assertion and a semisimple number-field
representation. A scalar extension embedding gives integral characters.
Alternatively, for a subgroup of the braid group one can pull a full
lattice back along an intertwiner over the number field. This latter
construction imposes semisimplicity only on the ambient representation.
-/

public section
namespace CatLib.Frobenius
open NumberField Module
open scoped nonZeroDivisors
open CategoryTheory MonoidalCategory ArtinBraid FusionCenter

variable {K k G V : Type*} [Field K] [NumberField K] [Field k] [IsAlgClosed k] [Algebra K k] [Monoid G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V)

omit [NumberField K] in
/-- A subaction after extension of scalars inherits an integral trace from
integrality of the ambient spectrum. -/
theorem trace_isIntegral_of_subaction {W : Type*} [AddCommGroup W] [Module k W]
    (a : Module.End K V) (b : Module.End k W)
    (i : TensorProduct K k V →ₗ[k] W) (hi : Function.Injective i)
    (he : ∀ x, i (a.baseChange k x) = b (i x))
    (hb : ∀ x : k, b.HasEigenvalue x → IsIntegral ℤ x) :
    IsIntegral ℤ (LinearMap.trace K V a) := by
  apply (isIntegral_algebraMap_iff (B := k)).mp
  rw [← LinearMap.trace_baseChange]
  suffices h : ∀ x : k, Module.End.HasEigenvalue (a.baseChange k) x → IsIntegral ℤ x by
    simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues _ h 1
  intro x hx
  obtain ⟨u, hu, h₀⟩ := hx.exists_hasEigenvector
  apply hb
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := i u)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => h₀ (hi (h.trans (map_zero i).symm))⟩
  rw [← he, Module.End.mem_eigenspace_iff.mp hu, map_smul]

variable {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- A semisimple action over the number field that embeds into the braid
action after scalar extension has an explicit projective integral form. -/
theorem exists_braid_integral_form [ρ.IsSemisimpleRepresentation]
    (h : MonochromaticBraidSpectrum k C)
    (X S : C) [Simple S] {n : ℕ} (p : G →* GroupOn n)
    (i : TensorProduct K k V →ₗ[k] (S ⟶ InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n))
    (hi : Function.Injective i)
    (he : ∀ g x, i ((ρ g).baseChange k x) = braidMultiplicityAction k X S n (p g) (i x)) :
    ∃ (L : Submodule (𝓞 K) V) (σ : Representation (𝓞 K) G L)
      (e : TensorProduct (𝓞 K) K L ≃ₗ[K] V),
      Module.Finite (𝓞 K) L ∧ Module.Projective (𝓞 K) L ∧
      (∀ g (x : L), (σ g x : V) = ρ g x) ∧
      (∀ g x, e ((σ g).baseChange K x) = ρ g (e x)) := by
  exact exists_projective_integral_form ρ fun g =>
    trace_isIntegral_of_subaction (ρ g) _ i hi (he g) (h X S n (p g))

omit [FiniteDimensional K V] in
/-- Intersect an invariant lattice with an equivariantly embedded space.
Clearing the denominator of one vector at a time proves fullness. -/
theorem invariant_lattice_pullback {W H : Type*} [AddCommGroup W] [Module K W]
    [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [Monoid H]
    (τ : Representation K H W) (p : H →* G)
    (j : W →ₗ[K] V) (hj : Function.Injective j) (he : ∀ g x, j (τ g x) = ρ (p g) (j x))
    {L : Submodule (𝓞 K) V} (hfg : L.FG) (hspan : Submodule.span K (L : Set V) = ⊤)
    (hs : ∀ g x, x ∈ L → ρ g x ∈ L) :
    ∃ M : Submodule (𝓞 K) W, M.FG ∧ Submodule.span K (M : Set W) = ⊤ ∧
      ∀ g x, x ∈ M → τ g x ∈ M := by
  let M := L.comap (j.restrictScalars (𝓞 K))
  refine ⟨M, ?_, ?_, ?_⟩
  · have : Module.Finite (𝓞 K) L := Module.Finite.iff_fg.mpr hfg
    let t : M →ₗ[𝓞 K] L :=
      (j.restrictScalars (𝓞 K)).restrict (p := M) (q := L) (fun _ hx => hx)
    exact Module.Finite.iff_fg.mp (Module.Finite.of_injective t fun x y h =>
      Subtype.ext (hj (congrArg Subtype.val h)))
  · have := (isLocalizedModule_iff_isBaseChange (𝓞 K)⁰ K L.subtype).mpr
      (lattice_isBaseChange hspan)
    apply Submodule.eq_top_iff'.mpr
    intro x
    obtain ⟨⟨u, s⟩, hu⟩ := IsLocalizedModule.surj (𝓞 K)⁰ L.subtype (j x)
    have hne : algebraMap (𝓞 K) K s.val ≠ 0 :=
      (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr (nonZeroDivisors.ne_zero s.property)
    have hx : (algebraMap (𝓞 K) K s.val) • x ∈ M := by
      change j (_ • x) ∈ L
      rw [map_smul, IsScalarTower.algebraMap_smul]
      change s • j x ∈ L
      rw [show s • j x = u.val from hu]
      exact u.property
    exact (Submodule.smul_mem_iff _ hne).mp (Submodule.subset_span hx)
  · intro g x hx
    change j (τ g x) ∈ L
    rw [he]
    exact hs _ _ hx

/-- Once the ambient braid action has a semisimple number-field form, every
subrepresentation defined over the same field of any restriction inherits
a full stable lattice. Semisimplicity of the restricted action is unnecessary. -/
theorem exists_restricted_braid_lattice {n : ℕ}
    (ρ₀ : Representation K (GroupOn n) V) [ρ₀.IsSemisimpleRepresentation]
    (h : MonochromaticBraidSpectrum k C) (X S : C) [Simple S]
    (e : TensorProduct K k V ≃ₗ[k] (S ⟶ InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n))
    (he : ∀ g x, e ((ρ₀ g).baseChange k x) = braidMultiplicityAction k X S n g (e x))
    {W : Type*} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    (τ : Representation K G W) (p : G →* GroupOn n)
    (j : W →ₗ[K] V) (hj : Function.Injective j) (hj' : ∀ g x, j (τ g x) = ρ₀ (p g) (j x)) :
    ∃ M : Submodule (𝓞 K) W, M.FG ∧ Submodule.span K (M : Set W) = ⊤ ∧
      ∀ g x, x ∈ M → τ g x ∈ M := by
  obtain ⟨L, hfg, hspan, hs⟩ := exists_invariant_lattice ρ₀ fun g =>
    trace_isIntegral_of_subaction (ρ₀ g) _ e.toLinearMap e.injective (he g) (h X S n g)
  exact invariant_lattice_pullback ρ₀ τ p j hj hj' hfg hspan hs

end CatLib.Frobenius
