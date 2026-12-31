/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:29:57 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.BraidFieldSpectrum
public import CatLib.FusionCategory.Frobenius.ColoredLattice

/-! # A full invariant projective lattice in every number field model

Here the field of coefficients can have arbitrary cardinality. A model
includes the comparison on the entire multiplicity space after tensoring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open ArtinBraid Representation Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

open NumberField ColoredBraid Module
open scoped TensorProduct

variable {K k G V W : Type*} [Field K] [Field k] [Algebra K k] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module k W]

def Realizes (ρ : Representation K G V) (σ : Representation k G W) : Prop :=
  ∃ e : k ⊗[K] V ≃ₗ[k] W, ∀ g x, e ((ρ g).baseChange k x) = σ g (e x)

variable [FiniteDimensional K V] [CharZero k]

theorem Realizes.splitting [CharZero K] {ρ : Representation K G V}
    {σ : Representation k G W} (h : Realizes ρ σ) :
    ρ.IsSemisimpleRepresentation ↔ σ.IsSemisimpleRepresentation := by
  obtain ⟨e,he⟩ := h
  let b := finBasis K V
  apply matrix_base_change (algebraMap K k) ρ σ b ((b.baseChange k).map e)
  intro g i j
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.map_apply,← he,
    Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,Basis.baseChange_apply,
    LinearMap.baseChange_tmul,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

variable [NumberField K]

/-- The lattice stays inside the prescribed representation space. -/
def HasLattice (ρ : Representation K G V) : Prop :=
  letI : Module (𝓞 K) V := Module.compHom V (algebraMap (𝓞 K) K)
  ∃ L : Submodule (𝓞 K) V, L.FG ∧ Module.Projective (𝓞 K) L ∧
    Submodule.span K (L : Set V) = ⊤ ∧ ∀ g x, x ∈ L → ρ g x ∈ L

theorem Realizes.lattice [IsAlgClosed k] {ρ : Representation K G V} {σ : Representation k G W}
    (h : Realizes ρ σ) (ss : σ.IsSemisimpleRepresentation)
    (spec : ∀ g z, Module.End.HasEigenvalue (σ g) z → IsIntegral ℤ z) : HasLattice ρ := by
  have hs := h.splitting.mpr ss
  obtain ⟨e,he⟩ := h
  let : Module (𝓞 K) V := Module.compHom V (algebraMap (𝓞 K) K)
  let : IsScalarTower (𝓞 K) K V := IsScalarTower.of_compHom (𝓞 K) K V
  obtain ⟨L,hL,hspan,hstable⟩ := exists_invariant_lattice ρ fun g =>
    trace_isIntegral_of_subaction (ρ g) (σ g) e.toLinearMap e.injective (he g) (spec g)
  exact ⟨L,hL,lattice_projective hL,hspan,hstable⟩

theorem word_lattice [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (spec : Palcoux.Proposition41) (pure : External.PureBraids)
    {I : Type*} {n : ℕ} (w : Fin n → I) (A : I → C) [HasBiproduct A] (S : C)
    (ρ : Representation K (stabilizer w) V)
    (h : Realizes ρ (multiplicityAction w k A S)) : HasLattice ρ :=
  h.lattice (mixed_braids k w A S pure) (mixed_spectra spec w A S)

end CatLib.Frobenius.Fields
