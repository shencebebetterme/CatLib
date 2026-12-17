/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:22:58 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.NormalizedTrace
public import CatLib.FusionCategory.IsotypicTracePairing
public import Mathlib.LinearAlgebra.Dual.Basis

/-! # The inverse of the pivotal trace pairing

For §8.2 of *Frobenius divisibility for fusion categories and their module
categories* (Hexagon 2612.01644v2), we need the trace pairing on the whole
endomorphism space of an object. The pairing is perfect for any pivot.
Its inverse can be used through the reconstruction formula `TraceDual`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Module FusionCenter
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C)

/-- The functional associated to `h` evaluates at `f` to `tr(f ≫ h)`.
Nondegeneracy is the trace separation lemma applied after composing with the pivot. -/
def tracePairingEquiv (V : C) : (V ⟶ V) ≃ₗ[k] Dual k (V ⟶ V) := by
  let e := ((Linear.comp (S := k) V V V).compr₂ (comparisonTrace k p.iso V)).flip
  have inj : Function.Injective e := by
    intro h h' he
    apply (cancel_mono (p.iso.app V).hom).mp
    apply quantumDimension_ext k p.iso
    intro f
    rw [← Category.assoc, ← Category.assoc]
    exact LinearMap.congr_fun he f
  refine LinearEquiv.ofBijective e ⟨inj, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj
  exact Subspace.dual_finrank_eq.symm

theorem tracePairingEquiv_apply {V : C} (h f : V ⟶ V) :
    tracePairingEquiv k p V h f = quantumDimension k ((f ≫ h) ≫ (p.iso.app V).hom) := rfl

variable {V : C} {ι : Type*} [Fintype ι]

/-- The two families reconstruct every endomorphism via `h = ∑ i, tr(fᵢ ≫ h) • gᵢ`. -/
def TraceDual (f g : ι → (V ⟶ V)) : Prop :=
  ∀ h : V ⟶ V, ∑ i, quantumDimension k ((f i ≫ h) ≫ (p.iso.app V).hom) • g i = h

/-- The basis dual to `b` for the pairing `(f, g) ↦ tr(f ≫ g)`. -/
def traceDualBasis (b : Basis ι k (V ⟶ V)) : Basis ι k (V ⟶ V) :=
  b.dualBasis.map (tracePairingEquiv k p V).symm

/-- The pivotal trace against the `i`th dual vector extracts the `i`th coefficient. -/
theorem traceDualBasis_pair (b : Basis ι k (V ⟶ V)) (h : V ⟶ V) (i : ι) :
    quantumDimension k ((h ≫ traceDualBasis k p b i) ≫ (p.iso.app V).hom) = b.repr h i := by
  rw [← tracePairingEquiv_apply, traceDualBasis, Basis.map_apply,
    LinearEquiv.apply_symm_apply, Basis.dualBasis_apply]

/-- Any basis of `End(V)` gives a trace-dual pair. -/
theorem traceDual_traceDualBasis (b : Basis ι k (V ⟶ V)) :
    TraceDual k p b (traceDualBasis k p b) := by
  intro h
  refine Eq.trans ?_ ((traceDualBasis k p b).sum_repr h)
  apply Finset.sum_congr rfl
  intro i _
  change _ = b.dualBasis.repr (tracePairingEquiv k p V h) i • _
  rw [Basis.dualBasis_repr, tracePairingEquiv_apply]

/-- The usual Kronecker pairing `tr(bᵢ ≫ gⱼ) = δᵢⱼ` suffices for reconstruction. -/
theorem traceDual_of_kronecker [DecidableEq ι] (b : Basis ι k (V ⟶ V))
    (g : ι → (V ⟶ V))
    (hg : ∀ i j, quantumDimension k ((b i ≫ g j) ≫ (p.iso.app V).hom) =
      if i = j then 1 else 0) :
    TraceDual k p b g := by
  have eq : g = ⇑(traceDualBasis k p b) := by
    funext j
    apply (tracePairingEquiv k p V).injective
    apply b.ext
    intro i
    rw [tracePairingEquiv_apply, tracePairingEquiv_apply, hg, traceDualBasis_pair,
      Basis.repr_self, Finsupp.single_apply]
  rw [eq]
  exact traceDual_traceDualBasis k p b

end CatLib.Frobenius
