/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:47:55 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BimoduleInvertible
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # The normalizer quotient of the invertible classes in C(G,ω,H,ψ) -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open Subgroup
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
local notation "U" => (Skeleton D)ˣ
local notation "N" => normalizer H
local notation "π" => QuotientGroup.mk' (H.subgroupOf (normalizer H))

abbrev carrier (u : U) := (fromSkeleton D).obj (u : Skeleton D)

omit [IsAlgClosed k] [CharZero k] in
theorem carrier_invertible (u : U) : IsTensorInvertible (carrier u) :=
  (isTensorInvertible_iff_isUnit _).mpr (by
    unfold carrier
    rw [toSkeleton_fromSkeleton_obj]
    exact u.isUnit)

theorem exists_normalizerDegree (u : U) : ∃ x : N, HasDegree (carrier u) x.val := by
  let := FusionCategory.simpleUnit (C := D) k
  let := (carrier_invertible u).simple
  obtain ⟨x,hx⟩ := exists_degree (carrier u)
  exact ⟨⟨x,hx.normalizes (carrier_invertible u)⟩,hx⟩

def supportCoset (u : U) : N ⧸ H.subgroupOf N := π (exists_normalizerDegree u).choose

private theorem supportCoset_eq (u : U) (x : N) :
    supportCoset u = π x ↔ HasDegree (carrier u) x.val := by
  let a := (exists_normalizerDegree u).choose
  have h : HasDegree (carrier u) a.val := (exists_normalizerDegree u).choose_spec
  change (↑a : N ⧸ H.subgroupOf N) = ↑x ↔ _
  rw [QuotientGroup.eq]
  change a.val⁻¹*x.val ∈ H ↔ _
  refine ⟨fun e => h.transport (DoubleCoset.eq.mpr ⟨1,H.one_mem,_,e,by group⟩), fun hx => ?_⟩
  have d := h.finrank_of_invertible (carrier_invertible u) x.val
  by_contra ne
  rw [ite_eq_right ne] at d
  let := (carrier u).X.property.2 x.val
  let : Nontrivial ((carrier u).X.obj.obj ⟨x.val⟩) := hx
  exact (Module.finrank_pos (R := k) (M := (carrier u).X.obj.obj ⟨x.val⟩)).ne' d

/-- Send an invertible class to its supporting coset in N_G(H)/H. -/
def normalizerHom : U →* (N ⧸ H.subgroupOf N) :=
  MonoidHom.mk' supportCoset (by
    intro u v
    let x := (exists_normalizerDegree u).choose
    let y := (exists_normalizerDegree v).choose
    change supportCoset (u*v) = π x * π y
    rw [← map_mul]
    apply (supportCoset_eq _ _).mpr
    have e : toSkeleton (carrier u ⊗ carrier v) = toSkeleton (carrier (u*v)) := by
      unfold carrier
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj,
        toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj]
      rfl
    obtain ⟨t⟩ := toSkeleton_eq_toSkeleton_iff.mp e
    exact ((exists_normalizerDegree u).choose_spec.mul
      (exists_normalizerDegree v).choose_spec).of_retract (.ofIso t))

theorem normalizerHom_eq (u : U) (x : N) :
    normalizerHom u = π x ↔ HasDegree (carrier u) x.val := supportCoset_eq u x

theorem mem_kernel_iff (u : U) :
    u ∈ (normalizerHom (hω := hω) (hψ := hψ)).ker ↔ HasDegree (carrier u) 1 := by
  simpa only [MonoidHom.mem_ker,map_one,Subgroup.coe_one] using normalizerHom_eq u 1

end CatLib.GroupTheoreticalCategory
