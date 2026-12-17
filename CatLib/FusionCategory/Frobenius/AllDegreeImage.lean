/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:03:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullComparison

/-! # The trace comparison in every Hochschild degree

The auxiliary complex retains the coefficient and the last free factor of the
two-sided bar and projects every inner slot onto the tensor-unit summands.
A single denominator at a given full-support point works for every
homology class in a fixed degree. Thus it suffices to work with the
largest invariant submodule inside the image of this comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Hochschild HomologicalComplex
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096


namespace Hochschild.Bar
variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [BraidedCategory C] [IsCommMonObj B] [Abelian C] [MonoidalPreadditive C]
    {k : Type*} [Field k] [Linear k C] (p : Rotation k C)
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
attribute [local instance] bimodAbelian Rotation.trace_additive
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
local notation "M" => Bimod.regular (Mon.mk B)

def traceRange (G : ChainComplex D ℕ) (j : G ⟶ complex B M) (n : ℕ) :
    Submodule k ((invariantComplex B p M).homology n) :=
  LinearMap.range (homologyMap (traceComparison B p G j) n).hom

theorem local_factor_range [HasProjectiveResolutions D]
    (proj : ∀ n, Projective (middle B n))
    {S : Type*} [Monoid S] (σ : S → (𝟭 D ⟶ 𝟭 D))
    (hone : ∀ Z, (σ 1).app Z = 𝟙 Z)
    (hmul : ∀ s t Z, (σ (s*t)).app Z = (σ s).app Z ≫ (σ t).app Z)
    (a : S → (𝟙_ C ⟶ B)) (ha : ∀ s, (σ s).app M = Invariant.leftEnd B M (a s))
    (P : ProjectiveResolution M) (G : ChainComplex D ℕ)
    {U : D} (ε : G.X 0 ⟶ U) [Epi ε] (ex : LocalExactFor σ P G ε)
    (j : G ⟶ complex B M) (m : U ⟶ M) (hj : j.f 0 ≫ d B M 0 = ε ≫ m)
    (split : ∃ (s : S) (v : M ⟶ U), v ≫ m = (σ s).app M)
    (n : ℕ) :
    ∃ s : S, ∀ z : (invariantComplex B p M).homology n,
      homologyMap (coefficient B p M (a s)) n z ∈ traceRange B p G j n := by
  obtain ⟨s,u,h⟩ := local_factor B p proj σ hone hmul a ha P G ε ex j m hj split n
  refine ⟨s,fun z => ⟨u z,?_⟩⟩
  rw [h, ModuleCat.comp_apply]

end Hochschild.Bar

/-- The largest submodule in the given additive subspace. A denominator
that works simultaneously for all classes works for this submodule too. -/
def invariantPart (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module ℂ M] (U : Submodule ℂ M) : Submodule R M where
  carrier := {x | ∀ a : R, a • x ∈ U}
  zero_mem' := by intro a; rw [smul_zero]; exact U.zero_mem
  add_mem' hx hy a := by rw [smul_add]; exact U.add_mem (hx a) (hy a)
  smul_mem' c _ hx a := by rw [smul_smul]; exact hx _

theorem invariantPart_mem {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module ℂ M] {U : Submodule ℂ M} {x : M} (h : x ∈ invariantPart R U) : x ∈ U := by
  simpa only [one_smul] using h (1 : R)

namespace BraidCoinvariants.IndAlgebra
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (p : PivotalStructure C) (n : ℕ)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    bimodAbelian Rotation.trace_additive ind_resolutions homologyModule

def middleImage (G : ChainComplex D ℕ) (j : G ⟶ Bar.complex B P) :
    Submodule R ((indComplex p B).homology n) :=
  invariantPart R (Bar.traceRange B (indRotation p) G j n)

theorem middleImage_local (G : ChainComplex D ℕ) (j : G ⟶ Bar.complex B P)
    (S : Submonoid R) (hs : ∀ i, ExactAtPoints X S (G.d (i+2) (i+1)) (G.d (i+1) i))
    (split : ∃ (s : S) (v : P ⟶ cokernel (G.d 1 0)),
      v ≫ Bar.productMap B G j = leftScalar X P s.val) :
    ∃ s : S, ∀ z : (indComplex p B).homology n, s.val • z ∈ middleImage X p n G j := by
  obtain ⟨A,hA⟩ := regular_resolution X
  have ex := localExactFor_of_points X S A hA G (cokernel.π ((G).d 1 0))
    (exactAtPoints_cokernel X S _) hs
  obtain ⟨s,hu⟩ := Bar.local_factor_range B (indRotation p)
    (fun i => ind_projective ℂ (Bar.middle B i)) (denominators X S)
    (denominators_one X S) (denominators_mul X S) (fun t => scalarPoint X t.val)
    (fun _ => rfl) A G (cokernel.π (G.d 1 0)) ex j (Bar.productMap B G j) (Bar.productMap_π B G j) split n
  refine ⟨s, fun z a => ?_⟩
  rw [smul_comm, homology_smul]
  exact hu _

end BraidCoinvariants.IndAlgebra
end CatLib.Frobenius
