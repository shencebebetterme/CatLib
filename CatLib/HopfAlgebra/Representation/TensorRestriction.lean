/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:58:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Antipode
public import CatLib.HopfAlgebra.FDRepDensity
public import CatLib.HopfAlgebra.HopfSubalgebra
public import CatLib.RepresentationTheory.Projective.DegreeDivisibility

/-! # Irreducibility from restriction to a Hopf subalgebra

Suppose the first representation is full on a Hopf subalgebra that acts
trivially in the second. The diagonal action then contains the first action
on its own. Convolution with its inverse recovers the second action as well.
Thus the diagonal and external tensor products have the same image.
-/

@[expose] public section
noncomputable section
namespace Hopf
open Coalgebra HopfAlgebra TensorProduct WithConv
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k H V W : Type*} [Field k] [Ring H] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

/-- Jacobson density for an irreducible representation over an algebraically closed field. -/
theorem IsIrreducibleRep.surjective [IsAlgClosed k] [FiniteDimensional k V] [Algebra k H]
    {ρ : H →ₐ[k] Module.End k V} (hρ : IsIrreducibleRep ρ) : Function.Surjective ρ := by
  let := Module.compHom V ρ.toRingHom
  let : IsScalarTower k H V := IsScalarTower.of_algebraMap_smul fun c v => by
    change ρ (algebraMap k H c) v = c • v
    rw [ρ.commutes]
    rfl
  let := hρ.1
  have : IsSimpleModule H V := by
    refine (isSimpleModule_iff _ _).2 ⟨fun U => ?_⟩
    rw [← Submodule.restrictScalars_eq_bot_iff k, ← Submodule.restrictScalars_eq_top_iff k]
    exact hρ.2 _ (fun a _ hu => U.smul_mem a hu)
  exact CatLib.ProjectiveRep.simple_lsmul_surjective k H V

/-- Surjective pullback preserves simplicity, without any dimension or field closure condition. -/
theorem IsIrreducibleRep.comp_surjective {A : Type*} [Algebra k H] [Ring A] [Algebra k A]
    {σ : A →ₐ[k] Module.End k V} (hσ : IsIrreducibleRep σ) {f : H →ₐ[k] A}
    (hf : Function.Surjective f) : IsIrreducibleRep (σ.comp f) := by
  refine ⟨hσ.1, fun U hU => hσ.2 _ ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := hf a
  exact hU x

/-- Transfer irreducibility across an intertwining linear equivalence. -/
theorem IsIrreducibleRep.of_equiv [Algebra k H] {ρ : H →ₐ[k] Module.End k V}
    {τ : H →ₐ[k] Module.End k W} (hρ : IsIrreducibleRep ρ) (e : V ≃ₗ[k] W)
    (he : IsRepHom ρ τ e.toLinearMap) : IsIrreducibleRep τ := by
  let := hρ.1
  refine ⟨e.injective.nontrivial, fun U hU => ?_⟩
  have h := hρ.2 (U.comap e.toLinearMap) fun a v hv => by
    change e (ρ a v) ∈ U
    rw [show e (ρ a v) = τ a (e v) from he.apply a v]
    exact hU _ _ hv
  rcases h with h | h
  · left
    refine eq_bot_iff.mpr fun w hw => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    have hv : v ∈ U.comap e.toLinearMap := hw
    rw [h, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  · right
    exact Submodule.eq_top_iff'.mpr fun w => by
      obtain ⟨v, rfl⟩ := e.surjective w
      exact (show v ∈ U.comap e.toLinearMap from h ▸ Submodule.mem_top)

variable [HopfAlgebra k H] {K : Subalgebra k H}
    {ρ : H →ₐ[k] Module.End k V} {τ : H →ₐ[k] Module.End k W}

/-- Restricting the tensor product to a Hopf subalgebra on which the second
factor is trivial leaves just the first action. -/
theorem tensorRep_of_trivial_on (hK : IsHopfSubalgebra K)
    (hτ : ∀ x ∈ K, τ x = algebraMap k (Module.End k W) (counit (R := k) x))
    (ρ : H →ₐ[k] Module.End k V) {x : H} (hx : x ∈ K) :
    tensorRep ρ τ x = TensorProduct.map (ρ x) 1 := by
  let f := Algebra.TensorProduct.map K.val K.val
  let g := (counit (R := k) (A := H)).lTensor H
  let l := (extTensorRep ρ τ).comp (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
  have eq (z : K ⊗[k] K) :
      extTensorRep ρ τ (f z) = l (TensorProduct.rid k H (g (f z))) := by
    induction z with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
    | tmul a b =>
      simp only [f, g, l, Algebra.TensorProduct.map_tmul, Subalgebra.val_apply,
        extTensorRep_tmul, hτ b b.2, Algebra.algebraMap_eq_smul_one,
        TensorProduct.map_smul_right, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        map_smul, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, map_one]
  obtain ⟨z, hz⟩ := hK.comul_mem x hx
  change f z = comul (R := k) x at hz
  rw [tensorRep_eq_extTensorRep, ← hz, eq z, hz,
    show g (comul (R := k) x) = x ⊗ₜ[k] (1 : k) from lTensor_counit_comul x,
    TensorProduct.rid_tmul, one_smul]
  simp [l]

/-- Restriction to the first factor and convolution cancellation recover
both independent tensor actions from the diagonal action. -/
theorem tensorRep_range_eq_of_restrict (hK : IsHopfSubalgebra K)
    (hρ : Function.Surjective (ρ.comp K.val))
    (hτ : ∀ x ∈ K, τ x = algebraMap k (Module.End k W) (counit (R := k) x)) :
    (tensorRep ρ τ).range = (extTensorRep ρ τ).range := by
  let T := tensorRep ρ τ
  let L := (extTensorRep ρ τ).comp (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
  let R := (extTensorRep ρ τ).comp (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
  have hL (a : H) : L a ∈ T.range := by
    obtain ⟨x, hx⟩ := hρ (ρ a)
    change ρ x = ρ a at hx
    refine ⟨x, ?_⟩
    change tensorRep ρ τ x = L a
    rw [tensorRep_of_trivial_on hK hτ ρ x.2, hx]
    simp [L]
  have hT : toConv T.toLinearMap = toConv L.toLinearMap * toConv R.toLinearMap := by
    ext a
    rw [(ℛ k a).convMul_apply]
    simp [T, L, R, tensorRep_eq_sum, ← TensorProduct.map_mul]
  have hR (b : H) : R b ∈ T.range := by
    have eq : toConv (L.toLinearMap ∘ₗ antipode k) * toConv T.toLinearMap =
        toConv R.toLinearMap := by
      rw [hT, ← mul_assoc, toConv_comp_antipode_mul, one_mul]
    change (toConv R.toLinearMap).ofConv b ∈ T.range
    rw [← eq, (ℛ k b).convMul_apply]
    exact T.range.sum_mem fun i _ => T.range.mul_mem (hL _) ⟨_, rfl⟩
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (tensorRep_eq_extTensorRep ρ τ a).symm⟩
  · rintro _ ⟨z, rfl⟩
    induction z with
    | add a b ha hb => rw [map_add]; exact T.range.add_mem ha hb
    | tmul a b =>
      have h := T.range.mul_mem (hL a) (hR b)
      simpa [L, R, ← TensorProduct.map_mul] using h

/-- A simple restriction tensored with a simple representation trivial on
the restricting Hopf subalgebra is simple. -/
theorem isIrreducibleRep_tensorRep_of_restrict [IsAlgClosed k]
    [FiniteDimensional k V] [FiniteDimensional k W] (hK : IsHopfSubalgebra K)
    (hρ : IsIrreducibleRep (ρ.comp K.val)) (hτ : IsIrreducibleRep τ)
    (ht : ∀ x ∈ K, τ x = algebraMap k (Module.End k W) (counit (R := k) x)) :
    IsIrreducibleRep (tensorRep ρ τ) := by
  let := hρ.1
  let := hτ.1
  have : Nontrivial (V ⊗[k] W) := Module.nontrivial_of_finrank_pos (R := k)
    (by rw [Module.finrank_tensorProduct]; exact Nat.mul_pos Module.finrank_pos Module.finrank_pos)
  apply isIrreducibleRep_of_surjective
  intro f
  change f ∈ (tensorRep ρ τ).range
  rw [tensorRep_range_eq_of_restrict hK hρ.surjective ht]
  exact surjective_extTensorRep (fun a => by
    obtain ⟨x, hx⟩ := hρ.surjective a
    exact ⟨x, hx⟩) hτ.surjective f

end Hopf
