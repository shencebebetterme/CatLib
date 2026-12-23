/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:35:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.BackwardTrace
public import CatLib.TensorCategory.Pivotal.Cover.AllDegrees

/-! # The integer indicators of the regular pivotal object -/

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

variable (k H) in
/-- The regular pivotal object of Shimizu §5.4. -/
def pair : PivotalPair (FiniteModuleRep k H) :=
  ⟨R,FiniteModuleRep.isoMk (((s).trans (s)).trans (Module.evalEquiv k H)).toModuleIso
    (fun h x => by
      apply LinearMap.ext
      intro p
      change (show Module.Dual k H from p) (S (S (h * (show H from x)))) =
        (show Module.Dual k H from p) (S (S h) * S (S x))
      rw [antipode_mul_antidistrib,antipode_mul_antidistrib])⟩

local notation "P" => pair k H
local notation "D" => PivotalPair.dual (pair k H)

theorem bidual_value (x : H) : bidualAutomorphism (P).lift x = S (S x) :=
  (Module.evalEquiv k H).symm_apply_apply _

theorem dual_value (p : Module.Dual k H) :
    (show Module.Dual k H from bidualAutomorphism (D).lift p) 1 = p 1 := by
  have e : (bidualAutomorphism (P).lift).symm (1 : H) = (1 : H) := by
    apply (bidualAutomorphism (P).lift).injective
    rw [LinearEquiv.apply_symm_apply,bidual_value,antipode_one,antipode_one]
  have h := LinearMap.congr_fun (bidualMap_mate_inverse (P).lift) p
  change (show Module.Dual k H from bidualAutomorphism (D).lift p) =
    (show Module.Dual k H from (bidualAutomorphism (P).lift).symm.toLinearMap.dualMap p) at h
  exact (DFunLike.congr_fun h (1 : H)).trans (congrArg p e)

theorem dual_inverse (p : Module.Dual k H) :
    (show Module.Dual k H from (bidualAutomorphism (D).lift).symm p) 1 = p 1 := by
  have h := dual_value (H := H) ((bidualAutomorphism (D).lift).symm p)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

variable {t : H} {l : WithConv (H →ₗ[k] k)}
    (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    (hl : l ∈ leftIntegrals (dualCounit k H)) (norm : l.ofConv t = 1)

def regularCoeff : IntegralCoefficient (regular k H) where
  t := t
  ht := ht
  q := (1 : H)
  p := l.ofConv
  sep := by
    intro x e
    have nz : l ≠ 0 := by intro h; subst l; exact zero_ne_one norm
    apply (form_bijective k H hl nz).1
    rw [map_zero]
    exact LinearMap.ext fun a => e a
  integral := by
    have h : (regular k H).eval (1 : H) = LinearMap.id («R» := k) (M := H) :=
      LinearMap.ext fun x => mul_one x
    rw [h,LinearMap.comp_id,toConv_ofConv]
    exact hl
  norm := by change l.ofConv (t * 1) = 1; rwa [mul_one]

def dualCoeff : IntegralCoefficient (PivotalPair.dual (pair k H)).obj where
  t := t
  ht := ht
  q := l.ofConv ∘ₗ (s).symm.toLinearMap
  p := Module.Dual.eval k H 1
  sep := by
    intro x e
    refine LinearMap.ext fun h => ?_
    obtain ⟨a,rfl⟩ := (finite_antipode_bijective k H).2 h
    have u : (show Module.Dual k H from x) (S a * 1) = 0 := e a
    rwa [mul_one] at u
  integral := by
    suffices e : Module.Dual.eval k H 1 ∘ₗ (D).obj.eval
        (l.ofConv ∘ₗ (s).symm.toLinearMap) = l.ofConv by rwa [e,toConv_ofConv]
    refine LinearMap.ext fun h => ?_
    change l.ofConv ((s).symm ((s) h * 1)) = _
    rw [mul_one,LinearEquiv.symm_apply_apply]
  norm := by
    change l.ofConv ((s).symm ((s) t * 1)) = 1
    rwa [mul_one,LinearEquiv.symm_apply_apply]

variable (k H) in
theorem positive_degree (m : ℕ) : kmn k H (m+1) = positive k (D) m 1 := by
  obtain ⟨u,hu,f,hf,h⟩ := exists_normalized_pair k H
  rw [kmn_integral k H hu hf h,← Nat.cast_succ,integerPower_nat,forward _ (dualCoeff hu hf h)]
  let x := power k H (m+1) u
  refine Eq.trans ?_ (dual_inverse (H := H) ((D).obj.ρ x (dualCoeff hu hf h).q)).symm
  change f.ofConv x = f.ofConv ((s).symm ((s) x * 1))
  rw [mul_one,LinearEquiv.symm_apply_apply]

variable (k H) in
theorem negative_degree (m : ℕ) : kmn k H (-((m+1 : ℕ) : ℤ)) = positive k (P) m (-1) := by
  obtain ⟨u,hu,f,hf,h⟩ := exists_normalized_pair k H
  let r := ℛ k u
  rw [kmn_negative k H hu hf h m r,backward (P) (regularCoeff hu hf h) m r]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (show H from bidualAutomorphism (P).lift (r.right i * 1)) =
      S (S (r.right i)) := (bidual_value _).trans (congrArg (fun x => S (S x)) (mul_one _))
  exact congrArg (fun z : H => f.ofConv (reversePower k H m (r.left i) * z)) e.symm

variable (k H) in
def unitEvaluation : (𝟙_ (C) ⟶ 𝟙_ (C)) ≃ₗ[k] k where
  toFun f := f.hom.hom (1 : k)
  invFun r := r • 𝟙 _
  left_inv f := hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring (mul_one (show k from f.hom.hom (1 : k)))))
  right_inv r := mul_one r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k H) in
theorem zero_degree : kmn k H 0 = empty k (P) 1 := by
  let e := unitEvaluation k H
  let c := closure (P)
  have he : e.conj (Linear.rightComp k (𝟙_ (C)) c) = e c • (1 : Module.End k k) := by
    apply LinearMap.ext_ring
    have h1 : e.symm 1 = 𝟙 _ := one_smul k _
    change e (e.symm 1 ≫ c) = e c * 1
    rw [h1,Category.id_comp,mul_one]
  rw [empty,pow_one,← LinearMap.trace_conj' _ e,he,map_smul,LinearMap.trace_one,
    Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one,kmn_zero]
  have h : bidualMap (P).lift.hom = S ^ 2 := by
    rw [pow_two]
    exact LinearMap.ext (bidual_value (k := k) (H := H))
  exact ((trace_bidualMap (P).lift.hom).trans (by rw [h]; rfl)).symm

/-- Shimizu, Theorem 5.7, over any field and at every integer degree. -/
theorem indicator_eq (n : ℤ) : kmn k H n = PivotalPair.indicator k (D) n 1 := by
  match n with
  | .ofNat (m+1) => exact positive_degree k H m
  | .negSucc m =>
    exact (negative_degree k H m).trans (positive_iso k (bidual (P)) m (-1))
  | .ofNat 0 =>
    have h := indicator_dual k (P) 0 (-1)
    rw [neg_zero,neg_neg] at h
    exact (zero_degree k H).trans h

end Regular
end CatLib.HopfIndicator
