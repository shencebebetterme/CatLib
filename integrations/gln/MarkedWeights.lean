/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:21:09 +08:00
-/
import integrations.gln.NormalizedPurity
import integrations.gln.CyclicVanishing
import integrations.gln.GaloisWeights
import CatLib.FusionCategory.Frobenius.QuotientVanishing

/-! # The sign of the Frobenius weights on the marked points of a curve

An arbitrary arithmetic quotient is allowed. Inertia needs bounded
exponent at the test points, which can belong to the omitted locus.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Weights
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open CommonElement

variable {A D V k K : Type} [Group A] [TopologicalSpace A] [Group D] [TopologicalSpace D]
  [Field k] [Finite k] [Field K] [Algebra k K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  [CharP k p] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A V}
  {f : GK K →* A} {i : D →* A} {Z : ValuationSubringSet K}


def marked (k : Type) [Field k] [Algebra k K] (f : GK K →* A) : Set A :=
  {x | ∃ (v : P k K) (s : ClosureValuationSubring K) (g : GK K),
    below s = v.val ∧ FrobAt g s ∧ IsConj (f g) x ∧
      ∃ r : ℕ, 0 < r ∧ ∀ h ∈ (places k K).inertia v, f (h^r) = 1}

omit [TopologicalSpace A] [Fact p.Prime] [CharP k p] [Finite k] in
theorem unramified_at (f : GK K →* A) (off : ∀ g ∈ InertiaOff₂ Z, f g = 1)
    {v : P k K} (h : v.val ∉ Z) : (places k K).Unramified f v := by
  rintro g ⟨s,e,hg⟩
  exact off g ⟨s,⟨RankOneTwistsMain.nt (e ▸ v.2.2),by rwa [e]⟩,hg⟩

omit [Fact p.Prime] [CharP k p] in
theorem simple_sign (global : B.IsFunField k K) (hl : (ℓ : k) ≠ 0)
    (few : Z.Finite) (cut : ∃ v ∈ Z, v ≠ ⊤)
    (cf : Continuous f) (surj : Function.Surjective f) (off : ∀ g ∈ InertiaOff₂ Z, f g = 1) :
    SameSign κ.toRingHom (marked k f) := by
  intro W _ _ _ σ c irr
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) σ.asModule
  let π := pull σ f
  have ct : PlaceContinuous κ.toRingHom π := c.comp cf
  have ir : π.IsIrreducible := irreducible_pull_dense c surj.denseRange irr
  have u (g) (hg : g ∈ InertiaOff₂ Z) : π g = 1 := by
    change σ (f g) = 1
    rw [off g hg,map_one]
  obtain ⟨τ,d,z,nz,det,span,same,eq⟩ := normalize_action global hl Z few cut ct ir u
  let S := (few.preimage (f := fun x : P k K => x.val) Subtype.val_injective.injOn).toFinset
  have outside (v : P k K) (hv : v ∉ S) (g) (hg : g ∈ (places k K).inertia v) :
      τ g = 1 := by
    rw [← same v g hg]
    change σ (f g) = 1
    have ev : v ∈ S ↔ v.val ∈ Z := Set.Finite.mem_toFinset _
    rw [unramified_at f off (v := v) (mt ev.mpr hv) g hg,map_one]
  apply same_of_radii (r := ‖z‖⁻¹) (inv_pos.mpr (norm_pos_iff.mpr nz))
  rintro x ⟨v,s,g,hs,hg,e,r,hr,kill⟩
  have k₁ (h) (m : h ∈ (places k K).inertia v) : τ (h^r) = 1 := by
    rw [map_pow,← same v h m,← map_pow π]
    change σ (f (h^r)) = 1
    rw [kill h m,map_one]
  have a := normalized_pure global hl d (finrank_pos (R := ℂ) (M := W))
    span det outside hr k₁ (x := g⁻¹) ⟨s,hs,g,hg,rfl⟩
  have q := eq g v.deg (actsAsPowerOnRootsOfUnity_of_frobAt global v hs hg)
  have h : (σ x).charpoly = (π g).charpoly := by
    apply charpoly_of_powers
    intro n
    rw [← map_pow,← map_pow]
    change character σ (x^n) = character σ (f (g^n))
    rw [map_pow f]
    exact character_conj σ (e.symm.pow n)
  refine ⟨v.deg,B2.one_le_place_degree ‹_› global v,?_⟩
  rw [h,inv_pow,← norm_pow]
  exact norm_inverse_twist q a

open Lean in
run_cmd do
  for name in [``normalize_simple, ``normalized_pure, ``normalize_action,
      ``simple_sign] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
