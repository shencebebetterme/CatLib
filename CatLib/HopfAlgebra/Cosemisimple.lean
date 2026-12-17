/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:15:21 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalRadical

/-!
# Cosemisimplicity and the coradical filtration (EGNO 1.13.5)

Stability under coaction is precisely stability under the convolution action.
The regular comodule detects semisimplicity of finite-dimensional comodules
via their matrix coefficients, and finite quotients of the dual detect the
vanishing of its radical.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Function WithConv TensorProduct finiteRational
open scoped Classical

universe u v w
variable {k : Type w} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
  {V : Type u} [AddCommGroup V] [Module k V]
local notation "ConvDual" => WithConv (C →ₗ[k] k)

namespace RightCoaction

variable (ρ : RightCoaction k C V)

/-- A vector subspace is a subcomodule iff it is stable under contraction by
every functional on the coalgebra. -/
theorem isStable_iff_contract (W : Submodule k V) :
    ρ.IsStable k W ↔ ∀ (x : V), x ∈ W → ∀ a : C →ₗ[k] k,
      contract V a (ρ.coact x) ∈ W := by
  constructor
  · intro h x hx a
    obtain ⟨t, ht⟩ := h x hx
    rw [← ht, contract_rTensor]
    exact (contract W a t).property
  · intro h x hx
    rw [← rTensor_mkQ, LinearMap.mem_ker]
    apply contract_ext
    intro a
    rw [contract_rTensor, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h x hx a

/-- Change coordinates on the comodule vector space. -/
def congr {U : Type*} [AddCommGroup U] [Module k U] (e : V ≃ₗ[k] U) : RightCoaction k C U where
  coact := e.toLinearMap.rTensor C ∘ₗ ρ.coact ∘ₗ e.symm.toLinearMap
  coassoc := by
    apply LinearMap.ext
    intro x
    apply (TensorProduct.assoc k U C C).symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply contract_ext
    intro g
    apply contract_ext
    intro f
    rw [contract_rTensor, convolution_contract]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, contract_rTensor,
      LinearEquiv.symm_apply_apply]
    have h := LinearMap.congr_fun ρ.coassoc (e.symm x)
    change TensorProduct.assoc k V C C (ρ.coact.rTensor C (ρ.coact (e.symm x))) =
      (Coalgebra.comul (R := k)).lTensor V (ρ.coact (e.symm x)) at h
    rw [← convolution_contract, ← h, LinearEquiv.symm_apply_apply, contract_rTensor]
  counit := by
    apply LinearMap.ext
    intro x
    apply (TensorProduct.rid k U).injective
    change contract U (Coalgebra.counit (R := k))
      (e.toLinearMap.rTensor C (ρ.coact (e.symm x))) = TensorProduct.rid k U (x ⊗ₜ[k] (1 : k))
    rw [contract_rTensor]
    have h := LinearMap.congr_fun ρ.counit (e.symm x)
    have z : contract V (Coalgebra.counit (R := k)) (ρ.coact (e.symm x)) = e.symm x := by
      change TensorProduct.rid k V ((Coalgebra.counit (R := k)).lTensor V (ρ.coact (e.symm x))) = _
      rw [show (Coalgebra.counit (R := k)).lTensor V (ρ.coact (e.symm x)) =
        e.symm x ⊗ₜ[k] (1 : k) from h]
      simp
    simp [z]

theorem isStable_congr_iff {U : Type*} [AddCommGroup U] [Module k U] (e : V ≃ₗ[k] U)
    (W : Submodule k U) :
    (ρ.congr e).IsStable k W ↔ ρ.IsStable k (W.map e.symm.toLinearMap) := by
  rw [isStable_iff_contract, isStable_iff_contract, Submodule.map_equiv_eq_comap_symm]
  simp only [Submodule.mem_comap, LinearEquiv.symm_symm, LinearEquiv.coe_coe,
    congr, LinearMap.comp_apply, contract_rTensor]
  constructor
  · intro h x hx a
    simpa using h (e x) hx a
  · intro h x hx a
    exact h (e.symm x) (by simpa) a

end RightCoaction

attribute [local instance] Coradical.regularModule Coradical.regularTower

namespace RightCoaction
variable (ρ : RightCoaction k C V)

/-- Each linear functional on a comodule gives a matrix-coefficient map
into the regular comodule. -/
def coefficient (φ : Module.Dual k V) :
    letI := ρ.dualModule
    V →ₗ[ConvDual] C := by
  letI := ρ.dualModule
  let y (x : V) := (exists_coefficient φ (ρ.coact x)).choose
  have pair (a : ConvDual) (x : V) : a.ofConv (y x) = φ (a • x) :=
    ((exists_coefficient φ (ρ.coact x)).choose_spec a.ofConv).symm
  refine { toFun := y, map_add' := ?_, map_smul' := ?_ }
  · intro x z
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).1
    intro g
    change (toConv g).ofConv (y (x + z) - (y x + y z)) = 0
    rw [map_sub, map_add, pair, pair, pair, smul_add, map_add, sub_self]
  · intro a x
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).1
    intro g
    change (toConv g).ofConv (y (a • x) - a • y x) = 0
    rw [map_sub, Coradical.eval_smul, pair, pair, mul_smul, sub_self]

theorem coefficient_one (φ : Module.Dual k V) (x : V) :
    (1 : ConvDual).ofConv (ρ.coefficient φ x) = φ x := by
  let := ρ.dualModule
  have h : φ ((1 : ConvDual) • x) = (1 : ConvDual).ofConv (ρ.coefficient φ x) :=
    (exists_coefficient φ (ρ.coact x)).choose_spec _
  rwa [one_smul, eq_comm] at h

/-- Matrix coefficients embed a finite-dimensional comodule into finitely
many copies of the regular comodule. -/
theorem semisimple_of_regular [FiniteDimensional k V] [IsSemisimpleModule ConvDual C] :
    letI := ρ.dualModule
    IsSemisimpleModule ConvDual V := by
  let := ρ.dualModule
  let b := Module.finBasis k V
  let f := LinearMap.pi fun i => ρ.coefficient (b.coord i)
  apply IsSemisimpleModule.of_injective f
  intro x y h
  apply b.ext_elem
  intro i
  change b.coord i x = b.coord i y
  rw [← ρ.coefficient_one, ← ρ.coefficient_one _ y]
  exact congrArg (1 : ConvDual).ofConv (congrFun h i)

end RightCoaction

namespace RightCoaction

variable [Module (WithConv (C →ₗ[k] k)) V] [IsScalarTower k (WithConv (C →ₗ[k] k)) V]
  (ρ : RightCoaction k C V)
  (hρ : ∀ (a : WithConv (C →ₗ[k] k)) (x : V), contract V a.ofConv (ρ.coact x) = a • x)

include hρ in
/-- The stable subspaces are exactly the submodules over the dual algebra. -/
theorem isStable_iff_submodule (W : Submodule k V) :
    ρ.IsStable k W ↔ ∃ P : Submodule ConvDual V, P.restrictScalars k = W := by
  rw [isStable_iff_contract]
  constructor
  · intro h
    refine ⟨{ W.toAddSubmonoid with smul_mem' := ?_ }, rfl⟩
    intro a x hx
    rw [← hρ]
    exact h x hx _
  · rintro ⟨P, rfl⟩ x hx g
    rw [show contract V g (ρ.coact x) = toConv g • x from hρ (toConv g) x]
    exact P.smul_mem _ hx

include hρ in
/-- Stable complements characterize semisimplicity over the dual algebra. -/
theorem semisimple_iff_stable_complement :
    IsSemisimpleModule ConvDual V ↔ ∀ W : Submodule k V, ρ.IsStable k W →
      ∃ U : Submodule k V, ρ.IsStable k U ∧ IsCompl W U := by
  constructor
  · intro h W hw
    obtain ⟨P, rfl⟩ := (ρ.isStable_iff_submodule hρ W).mp hw
    obtain ⟨Q, hQ⟩ := exists_isCompl P
    exact ⟨Q.restrictScalars k, (ρ.isStable_iff_submodule hρ _).mpr ⟨Q, rfl⟩,
      (Submodule.isCompl_restrictScalars_iff k).2 hQ⟩
  · intro h
    rw [isSemisimpleModule_iff]
    constructor
    intro P
    obtain ⟨W, hW, hw⟩ := h (P.restrictScalars k)
      ((ρ.isStable_iff_submodule hρ _).mpr ⟨P, rfl⟩)
    obtain ⟨Q, rfl⟩ := (ρ.isStable_iff_submodule hρ W).mp hW
    exact ⟨Q, (Submodule.isCompl_restrictScalars_iff k).1 hw⟩

end RightCoaction

/-- It suffices to test stable complements on the standard finite-dimensional
vector spaces in the definition of cosemisimplicity. -/
theorem IsCosemisimpleCoalgebra.stable_complement (h : IsCosemisimpleCoalgebra k C)
    [FiniteDimensional k V] (ρ : RightCoaction k C V) (W : Submodule k V)
    (hw : ρ.IsStable k W) : ∃ U : Submodule k V, ρ.IsStable k U ∧ IsCompl W U := by
  let e := (Module.finBasis k V).equivFun
  have eq : (W.map e.toLinearMap).map e.symm.toLinearMap = W := by
    ext x
    simp [Submodule.map_equiv_eq_comap_symm]
  obtain ⟨U, hU, hc⟩ := h _ (ρ.congr e) (W.map e.toLinearMap)
    ((ρ.isStable_congr_iff e _).2 (eq.symm ▸ hw))
  refine ⟨U.map e.symm.toLinearMap, (ρ.isStable_congr_iff e U).1 hU, ?_⟩
  simpa only [eq] using Submodule.isCompl_map e.symm hc

open scoped ModuleCat

/-- All rational finite-dimensional dual modules over a cosemisimple
coalgebra are semisimple modules. -/
theorem IsCosemisimpleCoalgebra.semisimple_module (h : IsCosemisimpleCoalgebra k C)
    (X : FiniteRightComodule k C) : IsSemisimpleModule ConvDual X.obj := by
  have := X.property.1
  apply (X.coaction.semisimple_iff_stable_complement
    (fun a x => contract_coact (WithConv.linearEquiv k _) X a x)).2
  exact h.stable_complement X.coaction

namespace Coradical

variable (k) (x : C)

/-- The finite quotient detected by a coalgebra element is a rational
module. Its matrix coefficients descend through the same evaluation ideal. -/
theorem rational_quotient :
    finiteRational (WithConv.linearEquiv k (C →ₗ[k] k))
      (ModuleCat.of ConvDual (ConvDual ⧸ evaluationIdeal k x)) := by
  let I := evaluationIdeal k x
  let B := ConvDual ⧸ I
  have : FiniteDimensional k B := finite_quotient k x
  -- The bundled module uses restriction of scalars, while the quotient has
  -- its native k-module instance. An intertwining equivalence identifies them.
  have aux (M : ModuleCat.{max v w} ConvDual) (e : B ≃ₗ[ConvDual] M) :
      finiteRational (WithConv.linearEquiv k (C →ₗ[k] k)) M := by
    refine ⟨FiniteDimensional.of_surjective (e.restrictScalars k).toLinearMap e.surjective, ?_⟩
    intro y φ
    let p := φ.comp ((LinearMap.toSpanSingleton ConvDual M y).restrictScalars k)
    obtain ⟨z, hz⟩ := exists_eval k x p (by
      intro a ha
      change φ (a • y) = 0
      obtain ⟨u, rfl⟩ := e.surjective y
      have zero : a • u = (0 : B) := by
        change Ideal.Quotient.mk I a * u = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
      rw [← map_smul, zero]
      change φ (e.toLinearMap 0) = 0
      rw [e.toLinearMap.map_zero, φ.map_zero])
    exact ⟨z, fun a => (hz a).symm⟩
  exact aux (ModuleCat.of ConvDual B) (LinearEquiv.refl ConvDual B)

end Coradical

/-- Cosemisimplicity kills the Jacobson radical of the full dual. The
finite-dimensional rational quotients detect every coalgebra element. -/
theorem IsCosemisimpleCoalgebra.jacobson_eq_bot (h : IsCosemisimpleCoalgebra k C) :
    Ring.jacobson ConvDual = ⊥ := by
  apply bot_unique
  intro a ha
  refine (Submodule.mem_bot _).mpr (WithConv.ext (LinearMap.ext fun x => ?_))
  let I := Coradical.evaluationIdeal k x
  let B := ConvDual ⧸ I
  let X : FiniteRightComodule k C := ⟨ModuleCat.of ConvDual B, Coradical.rational_quotient k x⟩
  let := h.semisimple_module X
  have z := Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator ConvDual X.obj ha) (1 : B)
  change Ideal.Quotient.mk I a * 1 = 0 at z
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at z
  exact Coradical.eval_zero k z

variable (k C)

/-- A coalgebra is cosemisimple exactly when its full dual has zero Jacobson
radical. The dual algebra itself need not be Artinian. -/
theorem cosemisimple_iff_jacobson_eq_bot :
    IsCosemisimpleCoalgebra k C ↔ Ring.jacobson ConvDual = ⊥ := by
  refine ⟨fun h => h.jacobson_eq_bot, ?_⟩
  intro h n ρ
  let := Coradical.regular_semisimple_of_jacobson_eq_bot h
  let := ρ.dualModule
  let := ρ.dualModule_tower
  exact (ρ.semisimple_iff_stable_complement (fun _ _ => rfl)).1 ρ.semisimple_of_regular

/-- EGNO Proposition 1.13.5, coalgebra part, for arbitrary coalgebras. -/
theorem cosemisimple_iff_coradical_eq :
    IsCosemisimpleCoalgebra k C ↔
      coalgebraCoradicalFiltration k C 0 = coalgebraCoradicalFiltration k C 1 :=
  (cosemisimple_iff_jacobson_eq_bot k C).trans (coalgebraCoradical_eq_iff_jacobson k C).symm

end CatLib
