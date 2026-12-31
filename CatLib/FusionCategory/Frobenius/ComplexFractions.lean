/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:45:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedFractions
public import CatLib.FusionCategory.Frobenius.FunctionLayer

/-! # Rational functions of an algebraized configuration cover -/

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

open Topology Mixed
variable {Z N : Type} [TopologicalSpace Z] [Field N] [Algebra ℂ N]
    {q : C(Z,Space n)} {j : functions q →+* N} {z : Fin n → N}

structure CoordinateField (j : functions q →+* N) (z : Fin n → N) : Prop where
  injective : Injective j
  fractions : Fractions j
  constant : ∀ c : ℂ, ∀ a : functions q, a.val = algebraMap ℂ _ c → j a = algebraMap ℂ N c
  vars : ∀ i, ∀ a : functions q, a.val = variableAt q i → j a = z i

namespace CoordinateField
variable (H : CoordinateField j z)
include H

theorem polynomial (b : MvPolynomial (Fin n) ℂ) (a : functions q)
    (e : a.val = eval₂Hom (algebraMap ℂ _) (variableAt q) b)
    (hn : 0 < n) [Nonempty Z] (sur : Surjective q) : j a = aeval z b := by
  let t := coordinates q hn sur
  let f := (Subring.inclusion (sub_functions q)).comp t.map
  have eq : j.comp f = (aeval z : MvPolynomial (Fin n) ℂ →ₐ[ℂ] N).toRingHom := by
    apply ringHom_ext
    · intro c
      rw [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
      exact H.constant c _ (eval₂Hom_C _ _ _)
    intro i
    change j (f (X i)) = aeval z (X i)
    rw [aeval_X]
    exact H.vars i _ (eval₂Hom_X' _ _ _)
  exact (show a = f b from Subtype.ext e).symm ▸ RingHom.congr_fun eq b

variable [Nonempty Z] (hn : 0 < n) (sur : Surjective q)
include hn sur

theorem independent : AlgebraicIndependent ℂ z := by
  intro a b h
  let t := coordinates q hn sur
  apply t.injective
  apply Subring.inclusion_injective (sub_functions q)
  apply H.injective
  rw [H.polynomial a _ rfl hn sur,H.polynomial b _ rfl hn sur,h]

theorem base (a : functions q) (m : a.val ∈ baseFunctions q) :
    j a ∈ IntermediateField.adjoin ℂ (range z) := by
  let t := coordinates q hn sur
  let i := Subring.inclusion (sub_functions q)
  let l := j.comp i
  have val (b) : l (t.map b) = aeval z b := H.polynomial b _ rfl hn sur
  obtain ⟨r,b,e⟩ := t.frac ⟨_,m⟩
  have eq := congrArg l e
  rw [map_mul,map_pow,val,val] at eq
  refine (IntermediateField.mem_adjoin_range_iff ℂ z _).mpr ⟨b,product n ℂ ^ r,?_⟩
  rw [map_pow,eq_div_iff (pow_ne_zero _ (by rw [← val]; exact (t.unit_map.map l).ne_zero))]
  exact eq

theorem deck {U : Type} [Group U] [Finite U] [MulAction U Z]
    (C : IsQuotientCoveringMap q U) (L : PointModel q)
    {σ : U →* RingAut N} (faithful : Injective σ)
    (equiv : ∀ g a, σ g (j a) = j ((regular_stable C).action g a)) :
    Over σ (IntermediateField.adjoin ℂ (range z)) := by
  refine H.fractions.over equiv H.injective faithful (fun a ha => ?_) ?_
  · apply H.base hn sur
    rw [← L.invariants C]
    exact ⟨a.property,fun g => congrArg Subtype.val (ha g)⟩
  have aux (a : functions q) (m : a.val ∈ baseFunctions q) (g : U) : σ g (j a) = j a := by
    rw [equiv]
    exact congrArg j (Subtype.ext (((L.invariants C).ge m).2 g))
  intro x hx g
  apply fixed_vars _ _ hx
  · intro c
    let a : functions q := ⟨_,sub_functions q (constant_base q c)⟩
    rw [← H.constant c a rfl]
    exact aux a (constant_base q c) g
  intro i
  have v := (coordinates q hn sur).le (poly_coord _ _ i)
  let a : functions q := ⟨_,sub_functions q v⟩
  rw [← H.vars i a rfl]
  exact aux a v g

end CoordinateField

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
