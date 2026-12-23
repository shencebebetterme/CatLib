/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:40:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.PivotalRegular
public import CatLib.TensorCategory.Pivotal.Cover.Scaling
public import CatLib.HopfAlgebra.SemisimpleFinite

/-! # Duality of the regular pivotal object and the indicator of degree −1 -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open HopfAlgebra Coalgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H

namespace Regular
open QuantumDouble
local notation "S" => antipode k (A := H)
local notation "s" => LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)
local notation "R" => regular k H

local notation "P" => pair k H
local notation "D" => PivotalPair.dual (pair k H)
local notation "Δ" => comul («R» := k) (A := H)
local notation "c" => kmn k H (-1)
variable {t : H} (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H)) (nz : t ≠ 0)

include ht nz in
theorem square_integral : S (S t) = c • t := by
  let L := leftIntegrals (Bialgebra.counitAlgHom k H)
  have ht' : S (S t) ∈ L := by
    intro a
    obtain ⟨y,rfl⟩ := (finite_antipode_bijective k H).2 a
    obtain ⟨x,rfl⟩ := (finite_antipode_bijective k H).2 y
    change S (S x) * S (S t) = counit («R» := k) (S (S x)) • _
    rw [← antipode_mul_antidistrib,← antipode_mul_antidistrib,ht,map_smul,map_smul,
      counit_antipode,counit_antipode]
    rfl
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one (finrank_leftIntegrals k H)
    (show (⟨t,ht⟩ : L) ≠ 0 from fun h => nz (congrArg Subtype.val h)) (⟨_,ht'⟩ : L)
  have e : b • t = S (S t) := congrArg Subtype.val hb
  obtain ⟨f,hf,nf⟩ := exists_dual_leftIntegral k H
  have w := apply_leftIntegral_ne_zero k H hf nf ht nz
  let l := (f.ofConv t)⁻¹ • f
  have hl : l ∈ leftIntegrals (dualCounit k H) :=
    (leftIntegrals (dualCounit k H)).smul_mem _ hf
  have h : l.ofConv t = 1 := inv_mul_cancel₀ w
  have ec := kmn_negative k H ht hl h 0 (ℛ k t)
  have he := congrArg (l.ofConv ∘ₗ S ∘ₗ S) (sum_counit_smul (ℛ k t))
  change (c) = _ at ec
  have h0 (x : H) : reversePower k H 0 x = algebraMap k H (counit («R» := k) x) := rfl
  simp only [h0,← Algebra.smul_def,map_smul] at ec
  simp only [map_sum,map_smul,LinearMap.comp_apply] at he
  rw [he,← e,map_smul,h,smul_eq_mul,mul_one] at ec
  rw [ec,e]

variable (k H) in
theorem minus_one_ne_zero : kmn k H (-1) ≠ 0 := by
  obtain ⟨x,hx,nx⟩ := exists_leftIntegral k H
  intro h
  have he := square_integral hx nx
  rw [h,zero_smul] at he
  exact nx ((map_eq_zero_iff _ (finite_antipode_bijective k H).1).mp
    ((map_eq_zero_iff _ (finite_antipode_bijective k H).1).mp he))

/-- Shimizu's map ψ, contracting the first factor of the integral. -/
def psi (u : H) : Module.Dual k H →ₗ[k] H :=
  (dualTensorHomEquiv k (Module.Dual k H) H)
    (TensorProduct.map (Module.evalEquiv k H).toLinearMap LinearMap.id (Δ u))

theorem psi_apply {ι : Type*} (r : Coalgebra.Repr k t ι) (p : Module.Dual k H) :
    psi t p = ∑ i ∈ r.index, p (r.left i) • r.right i := by
  simp only [psi,← r.eq,map_sum,LinearMap.sum_apply,TensorProduct.map_tmul]
  rfl

include ht nz in
theorem psi_bijective : Function.Bijective (psi (k := k) t) := by
  let r := ℛ k t
  have hi : Function.Injective (psi (k := k) t) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    refine LinearMap.ext fun x => ?_
    obtain ⟨q,rfl⟩ := (contraction_bijective k H ht nz r).2 x
    have h := congrArg q hp
    rw [psi_apply r,map_zero,map_sum] at h
    rw [contraction_apply,map_sum]
    simpa only [map_smul,smul_eq_mul,mul_comm] using! h
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).mp hi⟩

include ht in
theorem psi_action (h : H) (p : Module.Dual k H) :
    psi t ((D).obj.ρ h p) = h * psi t p := by
  let r := ℛ k t
  have e := integral_comul_slide ht h
  rw [← r.eq,Finset.mul_sum,Finset.mul_sum] at e
  have f := congrArg (fun u => TensorProduct.lid k H (p.rTensor H u)) e
  rw [psi_apply r,psi_apply r,Finset.mul_sum]
  simpa only [map_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul,LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul,mul_smul_comm] using! f

include ht nz in
theorem psi_pivotal (p : Module.Dual k H) :
    psi t (bidualAutomorphism (D).lift p) = (c)⁻¹ • S (S (psi t p)) := by
  let r := ℛ k t
  let q : Module.Dual k H := bidualAutomorphism (D).lift p
  have eq (x : H) : q (S (S x)) = p x := by
    have h := LinearMap.congr_fun (bidualMap_mate_inverse (P).lift) p
    change q = (show Module.Dual k H from (bidualAutomorphism (P).lift).symm.toLinearMap.dualMap p) at h
    rw [← bidual_value,h]
    exact congrArg p (LinearEquiv.symm_apply_apply _ _)
  have he : psi (S (S t)) q = S (S (psi t p)) := by
    rw [psi_apply (antipodeRepr k H (antipodeRepr k H r)),psi_apply r,map_sum,map_sum]
    simp only [antipodeRepr,eq,map_smul]
  rw [square_integral ht nz] at he
  have w : psi ((c) • t) q = (c) • psi t q := by
    simp only [psi,map_smul,LinearMap.smul_apply]
  rw [w] at he
  exact ((inv_smul_smul₀ (minus_one_ne_zero k H) (psi t q)).symm.trans
    (congrArg ((c)⁻¹ • ·) he))

omit [FiniteDimensional k H] in
/-- A linear test for a representation isomorphism to lift to the pivotal cover. -/
theorem lift_test {X Y : PivotalPair (FiniteModuleRep k H)} (e : X.obj ≅ Y.obj)
    (h : ∀ x : X.obj.V, bidualAutomorphism Y.lift (e.hom.hom.hom x) =
      e.hom.hom.hom (bidualAutomorphism X.lift x)) :
    e.hom ≫ Y.lift.hom = X.lift.hom ≫ (doubleDual (C)).map e.hom := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hy (w : Y.obj.V) : (Module.evalEquiv k Y.obj.V) (bidualAutomorphism Y.lift w) =
      Y.lift.hom.hom.hom w := (Module.evalEquiv k Y.obj.V).apply_symm_apply _
  have hx : (Module.evalEquiv k X.obj.V) (bidualAutomorphism X.lift x) =
      X.lift.hom.hom.hom x := (Module.evalEquiv k X.obj.V).apply_symm_apply _
  apply LinearMap.ext
  intro f
  change Module.Dual k Y.obj.V at f
  change (show Module.Dual k (Module.Dual k Y.obj.V) from Y.lift.hom.hom.hom (e.hom.hom.hom x)) f =
    (show Module.Dual k (Module.Dual k Y.obj.V) from
      (rightAdjointMate (rightAdjointMate e.hom)).hom.hom (X.lift.hom.hom.hom x)) f
  rw [← hy,h,← hx]
  exact (rightAdjointMate_apply e.hom f _).symm.trans
    (rightAdjointMate_apply (rightAdjointMate e.hom)
      (Module.evalEquiv k X.obj.V (bidualAutomorphism X.lift x)) f).symm

variable (k H) in
def scale : kˣ := Units.mk0 (kmn k H (-1)) (minus_one_ne_zero k H)

/-- Shimizu (5.10) and (5.11) via his integral map. -/
def dualIso (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H)) (nz : t ≠ 0) :
    D ≅ rescale k (P) (scale k H)⁻¹ := by
  let e : (D).obj ≅ (P).obj :=
    FiniteModuleRep.isoMk (LinearEquiv.ofBijective _ (psi_bijective ht nz)).toModuleIso
      (psi_action ht)
  refine PivotalPair.isoMk e (lift_test (X := D) (Y := rescale k (P) (scale k H)⁻¹) e ?_)
  intro p
  change (Module.evalEquiv k H).symm ((c)⁻¹ • Module.evalEquiv k H (S (S (psi t p)))) =
    psi t (bidualAutomorphism (D).lift p)
  rw [map_smul,LinearEquiv.symm_apply_apply,psi_pivotal ht nz]

variable (k H) in
theorem first : positive k (D) 0 1 = 1 := by
  obtain ⟨u,hu,f,hf,h⟩ := exists_normalized_pair k H
  rw [← positive_degree k H 0,kmn_integral k H hu hf h,← Nat.cast_succ,integerPower_nat,
    power_one]
  exact h

variable (k H) in
/-- Shimizu, Remark 5.8. -/
theorem self_dual_iff : Nonempty ((P) ≅ (D)) ↔ kmn k H (-1) = 1 := by
  obtain ⟨u,hu,nu⟩ := exists_leftIntegral k H
  let e := dualIso hu nu
  constructor
  · rintro ⟨i⟩
    have h := positive_iso k e 0 1
    rw [positive_scale,positive_iso k i,first,mul_one,zpow_neg_one] at h
    simpa [scale] using h.symm
  · intro h
    have he : scale k H = 1 := Units.ext h
    have h' : rescale k (P) (scale k H)⁻¹ = (P) := by
      rw [he,inv_one]
      unfold rescale
      exact congrArg (fun i => (⟨(P).obj,i⟩ : PivotalPair (C)))
        (Iso.ext (one_smul k (P).lift.hom))
    exact ⟨eqToIso h'.symm ≪≫ e.symm⟩

end Regular
end CatLib.HopfIndicator
