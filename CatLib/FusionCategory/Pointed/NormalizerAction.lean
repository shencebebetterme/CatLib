/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:57:33 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.NormalizerHom

/-! # Which normalizer cosets support invertibles?

A coset occurs exactly when the corresponding simple right module admits
a commuting left action. This criterion only involves the free right line.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open Bimodule MonoidalLeftAction Subgroup
open scoped MonoidalLeftAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

variable [IsAlgClosed k] [CharZero k]
local notation "N" => normalizer H
local notation "π" => QuotientGroup.mk' (H.subgroupOf (normalizer H))
local notation "M" => RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))

theorem simple_of_simple_right (P : D) (p : Simple (right P)) : Simple P := by
  let : PreservesFiniteColimits (actionLeft M (Alg).X) := (actionLeft_exact (Alg).X).2
  let E := actionModuleEquivalence (Alg) (Alg)
  let F := (leftActionMonad M (Alg).X).forget
  let : Simple (F.obj (E.functor.obj P)) := p
  let : Simple (E.functor.obj P) := F.simple_of_simple_obj _
  exact E.functor.simple_of_simple_obj _

theorem normalizerHom_range_iff (x : N) :
    π x ∈ (normalizerHom (hω := hω) (hψ := hψ)).range ↔
      Nonempty (ModObj (Alg).X ((rightModuleMonad (Alg).X).free.obj (L x.val))) := by
  constructor
  · rintro ⟨u,e⟩
    have h := (normalizerHom_eq u x).mp e
    obtain ⟨i⟩ := h.right_iso (carrier_invertible u)
    let : IsMonHom (Iso.refl (Alg).X).hom := inferInstanceAs (IsMonHom (𝟙 (Alg).X))
    exact ⟨ModObj.ofIso (Iso.refl (Alg).X) i.symm⟩
  · rintro ⟨a⟩
    let V := (rightModuleMonad (Alg).X).free.obj (L x.val)
    let P : D := ofLeftAction (A := Alg) (Alg) V
    let : Simple (RightModules.regular (Alg).X) := simple_regular H (Set.toFinite _) ψ hω hψ
    have sp : Simple (right P) := TwistedGradedVec.simple_freeLine ω hω (Alg).X x.val
    let := simple_of_simple_right P sp
    have inv := (invertible_iff_simple_right P).mpr sp
    let u := ((isTensorInvertible_iff_isUnit P).mp inv).unit
    refine ⟨u,(normalizerHom_eq u x).mpr ?_⟩
    have e : toSkeleton P = toSkeleton (carrier u) := (toSkeleton_fromSkeleton_obj _).symm
    obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp e
    have h : HasDegree P x.val := by
      have one : Nontrivial ((Alg).X.obj.obj ⟨1⟩) :=
        (hasDegree_unit (hω := hω) (hψ := hψ) 1).mpr H.one_mem
      exact (GradedVec.lineLeftFiber (Alg).X.obj (mul_one x.val)).toEquiv.nontrivial_congr.mp one
    exact h.of_retract (.ofIso i)

end CatLib.GroupTheoreticalCategory
