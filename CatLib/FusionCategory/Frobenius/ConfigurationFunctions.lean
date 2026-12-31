/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:23:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedRefinement
public import CatLib.FusionCategory.Frobenius.ConnectedOrbits

/-! # Integral functions on the connected complex refinement -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Topology
variable {Z : Type} [TopologicalSpace Z] (q : C(Z,Space n))

def variableAt (i : Fin n) : C(Z,ℂ) :=
  ⟨fun z => (q z).val i,(continuous_apply i).comp q.continuous.subtype_val⟩

def evaluate (z : Z) : C(Z,ℂ) →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ z).toRingHom

theorem form_value (d : Form n) (z : Z) :
    form (variableAt q) d z = form (q z).val d :=
  form_map (evaluate z) (variableAt q) d

theorem isUnitAt (d : Form n) : IsUnit (form (variableAt q) d) := by
  have nz (z : Z) : form (variableAt q) d z ≠ 0 := by
    rw [form_value]
    rcases d with _|(_|i)
    · exact one_ne_zero
    · exact (q z).2.2
    exact sub_ne_zero.mpr ((q z).2.1.ne i.2)
  apply IsUnit.of_mul_eq_one (⟨fun z => (form (variableAt q) d z)⁻¹,
    (form (variableAt q) d).continuous.inv₀ nz⟩ : C(Z,ℂ))
  exact ContinuousMap.ext fun z => mul_inv_cancel₀ (nz z)

def formUnits (d : Form n) : C(Z,ℂ)ˣ := (isUnitAt q d).unit

def baseFunctions : Subring C(Z,ℂ) :=
  openBase (algebraMap ℂ C(Z,ℂ)) (weight (formUnits q))

def functions : Subring C(Z,ℂ) := (integralClosure (baseFunctions q) C(Z,ℂ)).toSubring

theorem sub_functions : baseFunctions q ≤ functions q :=
  fun x h => isIntegral_algebraMap (x := (⟨x,h⟩ : baseFunctions q))

theorem value_eval (P : MvPolynomial (Fin n) ℂ) (z : Z) :
    eval₂Hom (algebraMap ℂ C(Z,ℂ)) (variableAt q) P z = eval (q z).val P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p t hp ht => simp only [map_add,ContinuousMap.add_apply,hp,ht]
  | mul_X p i hp =>
    simp only [map_mul,ContinuousMap.mul_apply,hp,eval₂Hom_X',eval_X]
    rfl

theorem independent_eval [Nonempty Z] (s : Surjective q) :
    Injective (eval₂Hom (algebraMap ℂ C(Z,ℂ)) (variableAt q)) := by
  let d := product n ℂ
  have nv (z : Fin n → ℂ) : eval z d ≠ 0 ↔ z ∈ shape n := by
    rw [← locus_eq ℂ]
    change _ ↔ aeval z d ≠ 0
    rw [aeval_eq_eval]
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have h : d ≠ 0 := fun e => (nv (q z).val).mpr (q z).2 (by rw [e,map_zero])
  intro a b eq
  apply mul_right_cancel₀ h
  apply MvPolynomial.funext
  intro v
  rw [map_mul,map_mul]
  by_cases m : v ∈ shape n
  · obtain ⟨y,hy⟩ := s ⟨v,m⟩
    have e := DFunLike.congr_fun eq y
    rw [value_eval,value_eval,hy] at e
    exact congrArg (· * _) e
  rw [not_not.mp (mt (nv v).mp m),mul_zero,mul_zero]

theorem coordinates [Nonempty Z] (positive : 0 < n) (s : Surjective q) :
    Parameters (algebraMap ℂ C(Z,ℂ)) (variableAt q) (baseFunctions q) (product n ℂ) :=
  parameters (fun _ => rfl) _ (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr positive.ne'))
    (independent_eval q s)

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem base_normal [Nonempty Z] (positive : 0 < n) (s : Surjective q) :
    IsDomain (baseFunctions q) ∧ IsIntegrallyClosed (baseFunctions q) := by
  let h := coordinates q positive s
  let _ := h.map.toAlgebra
  have := h.localization
  have dom := IsLocalization.isDomain_of_le_nonZeroDivisors (baseFunctions q)
    (powers_le_nonZeroDivisors_of_noZeroDivisors h.nz)
  exact ⟨dom,isIntegrallyClosed_of_isLocalization (baseFunctions q) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h.nz)⟩

theorem constant_base (c : ℂ) : algebraMap ℂ C(Z,ℂ) c ∈ baseFunctions q :=
  base_open _ _ (anyChoice _) (base_scalar _ _ _ c)

@[instance_reducible] def baseConstants : Algebra ℂ (baseFunctions q) :=
  ((algebraMap ℂ C(Z,ℂ)).codRestrict _ (constant_base q)).toAlgebra

@[instance_reducible] def functionConstants : Algebra ℂ (functions q) :=
  ((algebraMap ℂ C(Z,ℂ)).codRestrict (functions q) fun c => sub_functions q (constant_base q c)).toAlgebra

@[instance_reducible] def extendsBase : Algebra (baseFunctions q) (functions q) :=
  (Subring.inclusion (sub_functions q)).toAlgebra

theorem scalar_tower :
    let _ := baseConstants q
    let _ := functionConstants q
    let _ := extendsBase q
    IsScalarTower ℂ (baseFunctions q) (functions q) := by
  intro _ _ _
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

def atPoint (z : Z) : let _ := functionConstants q; functions q →ₐ[ℂ] ℂ :=
  let _ := functionConstants q
  { (evaluate z).comp (functions q).subtype with commutes' := fun _ => rfl }

def atBase (z : Z) : let _ := baseConstants q; baseFunctions q →ₐ[ℂ] ℂ :=
  let _ := baseConstants q
  { (evaluate z).comp (baseFunctions q).subtype with commutes' := fun _ => rfl }

theorem at_config [Nonempty Z] (positive : 0 < n) (s : Surjective q) (z : Z) :
    let h := coordinates q positive s
    let _ := baseConstants q
    config h (Point.mk (atBase q z)) = q z :=
  Subtype.ext rfl

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
