/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:32:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.GenericChains
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! # Surjective maps of adic completions

The power-series presentation follows constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451, Apache 2.0 (see LICENSES/gln),
AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Algebra/AdicCompletion/Noetherian.lean.
Here we first prove that completion preserves a surjection of rings.
Mathlib's power-series equivalence then supplies the presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000


open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
variable {I : Ideal A} {J : Ideal B} (f : A →+* B)

theorem mod_pow (e : I.map f = J) (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow,e]

def mod_level (e : I.map f = J) (n : ℕ) : AdicCompletion I A →+* B ⧸ J ^ n :=
  (Ideal.quotientMap _ f (mod_pow f e n)).comp (evalₐ I n).toRingHom

theorem mod_compat (e : I.map f = J) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp (mod_level f e n) = mod_level f e m := by
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective I A x
  simp only [mod_level,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    evalₐ_mk,Ideal.quotientMap_mk,Ideal.Quotient.factorPow,Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq,← map_sub]
  have t := a.property h
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] at t
  exact mod_pow f e m (by rw [← neg_sub]; exact neg_mem t)

def completed (e : I.map f = J) : AdicCompletion I A →+* AdicCompletion J B :=
  AdicCompletion.liftRingHom J (mod_level f e) (fun h => mod_compat f e h)

theorem completed_comp (e : I.map f = J) :
    (completed f e).comp (algebraMap A _) = (algebraMap B _).comp f := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  change evalₐ J n (completed f e (of I A x)) = evalₐ J n (of J B (f x))
  rw [completed,evalₐ_liftRingHom,evalₐ_of]
  simp [mod_level,Ideal.quotientMap_mk]


theorem completed_surjective [IsNoetherianRing A] [IsNoetherianRing B]
    (e : I.map f = J) (hf : Surjective f) : Surjective (completed f e) := by
  let a := algebraMap A (AdicCompletion I A)
  let b := algebraMap B (AdicCompletion J B)
  let g := completed f e
  have u : (I.map a).map g = J.map b := by
    rw [Ideal.map_map,show g.comp a = b.comp f from completed_comp f e,
      ← Ideal.map_map,e]
  have : IsAdicComplete (I.map a) _ := isAdicComplete_self I I.fg_of_isNoetherianRing
  have : IsAdicComplete ((I.map a).map g) (AdicCompletion J B) :=
    u.symm ▸ isAdicComplete_self J J.fg_of_isNoetherianRing
  apply surjective_of_mk_map_comp_surjective (I := I.map a) g
  intro z
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (evalOneₐ J y)
  obtain ⟨r,rfl⟩ := hf t
  refine ⟨a r,?_⟩
  rw [RingHom.comp_apply,Ideal.Quotient.eq,u,← ker_evalOneₐ_eq_map J J.fg_of_isNoetherianRing,
    RingHom.mem_ker,map_sub,sub_eq_zero]
  rw [show g (a r) = b (f r) from DFunLike.congr_fun (completed_comp f e) r]
  exact ht

theorem completion_noetherian [IsNoetherianRing A] (I : Ideal A) :
    IsNoetherianRing (AdicCompletion I A) := by
  obtain ⟨n,x,hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let f := (MvPolynomial.aeval (R := A) x).toRingHom
  have hf : Surjective f := fun z => ⟨MvPolynomial.C z,by simp [f]⟩
  have e : (MvPolynomial.idealOfVars (Fin n) A).map f = I := by
    rw [MvPolynomial.idealOfVars,Ideal.map_span,← range_comp]
    simpa [f,comp_def] using hx
  have := isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) A)
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) A).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ _ (completed_surjective f e hf)
end CatLib.Frobenius.Deformation
