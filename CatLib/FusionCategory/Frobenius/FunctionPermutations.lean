/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:24:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConfigurationFunctions

/-! # Permutation action on integral complex functions -/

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
variable {Z U : Type} [TopologicalSpace Z] [Group U] [MulAction U Z] (q : C(Z,Space n))

def translate (U Z : Type) [TopologicalSpace Z] [Group U] [MulAction U Z]
    [ContinuousConstSMul U Z] : U →* RingAut C(Z,ℂ) where
  toFun g := {
    toFun := ContinuousMap.compRightAlgHom ℂ ℂ (⟨_,continuous_const_smul g⁻¹⟩ : C(Z,Z))
    invFun := ContinuousMap.compRightAlgHom ℂ ℂ (⟨_,continuous_const_smul g⟩ : C(Z,Z))
    left_inv f := ContinuousMap.ext fun z => congrArg f (inv_smul_smul g z)
    right_inv f := ContinuousMap.ext fun z => congrArg f (smul_inv_smul g z)
    map_mul' _ _ := rfl
    map_add' _ _ := rfl }
  map_one' := RingEquiv.ext fun f => ContinuousMap.ext fun z =>
    congrArg f (show (1 : U)⁻¹ • z = z by rw [inv_one,one_smul])
  map_mul' g h := RingEquiv.ext fun f => ContinuousMap.ext fun z =>
    congrArg f (show (g*h)⁻¹ • z = h⁻¹ • g⁻¹ • z by rw [mul_inv_rev,mul_smul])

theorem stable_closure {R : Type} [CommRing R] {ρ : U →* RingAut R} {A : Subring R}
    (h : Stable ρ A) : Stable ρ (integralClosure A R).toSubring := by
  intro g x hx
  have t : A.subtype.IsIntegralElem x := hx
  exact RingHom.IsIntegralElem.of_comp (f := (h.action g).toRingHom) (g := A.subtype)
    (t.map (ρ g).toRingHom)

open ColoredBraid

variable [ContinuousConstSMul U Z]

theorem preserves_base (g : U) (s : Equiv.Perm (Fin n))
    (h : ∀ i, translate U Z g (variableAt q i) = variableAt q (s i)) :
    baseFunctions q ≤ (baseFunctions q).comap (translate U Z g).toRingHom := by
  have e (d : Form n) : Units.map (translate U Z g).toRingHom.toMonoidHom (formUnits q d) =
      formUnits q (rename s d) := by
    apply Units.ext
    change (translate U Z g).toRingHom (form (variableAt q) d) = form (variableAt q) _
    rw [form_map,show (translate U Z g).toRingHom ∘ variableAt q = variableAt q ∘ s from funext h,
      rename_form]
  apply iSup_le
  intro i
  refine generates _ _ ?_ ?_
  · intro b; exact constant_base q b
  intro t j _
  change (Units.map (translate U Z g).toRingHom.toMonoidHom (_ / _)).val ∈ baseFunctions q
  rw [map_div,e,e]
  exact every _ _ _ _

theorem fixed_base (g : U) (h : ∀ z, q (g • z) = q z) (x : baseFunctions q) :
    translate U Z g x.val = x.val := by
  apply ContinuousMap.ext
  intro z
  have s : ∀ (a : C(Z,ℂ)), a ∈ baseFunctions q → a (g⁻¹ • z) = a z := by
    change baseFunctions q ≤ (evaluate (g⁻¹ • z)).eqLocus (evaluate z)
    apply iSup_le
    intro i
    apply generates _ _ (fun _ => rfl)
    intro t j _
    have e (d) : Units.map (evaluate (g⁻¹ • z)).toMonoidHom (formUnits q d) =
        Units.map (evaluate z).toMonoidHom (formUnits q d) := by
      apply Units.ext
      change form (variableAt q) d (g⁻¹ • z) = form (variableAt q) d z
      rw [form_value,form_value,← h (g⁻¹ • z),smul_inv_smul]
    change (Units.map (evaluate (g⁻¹ • z)).toMonoidHom (_ / _)).val =
      (Units.map (evaluate z).toMonoidHom (_ / _)).val
    rw [map_div,map_div,e,e]
  exact s _ x.2

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
