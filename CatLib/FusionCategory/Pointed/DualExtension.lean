/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:17:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DualPointed
public import CatLib.FusionCategory.Pointed.ModuleConjugacy

/-! # The character extension of the pointed dual -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra Subgroup
open GroupTheoreticalCategory ExtensionH2
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P : SubgroupDatum h)
local notation "T" => TwistedGradedVec ω h
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "N" => normalizer (P.H : Set G)
local notation "π" => QuotientGroup.mk' (P.H.subgroupOf (normalizer P.H))
variable [IsAlgClosed k] [CharZero k]
local notation "U" => (Skeleton D)ˣ
local notation "B" => normalizerHom (hω := h) (hψ := P.law)

/-- Admissible subgroup data for a pointed Morita partner. The `Matches`
clause tests a scalar coboundary via `translated_cochain`. -/
structure Admissible : Prop where
  abelian : IsMulCommutative P.H
  normal : P.H.Normal
  invariant (x : G) : P.Matches P x

/-- Naidu 3.4 in the cochain convention for left modules. -/
theorem pointed_dual_iff : IsPointedTensorCategory (C := D) ↔ P.Admissible := by
  rw [pointed_iff]
  constructor
  · rintro ⟨ab,n,r⟩
    refine ⟨ab,n,fun x => ⟨(normal_iff_map_conj_eq.mp n x).symm,?_⟩⟩
    let y : N := ⟨x,mem_normalizer_iff_map_conj_eq.mpr (normal_iff_map_conj_eq.mp n x)⟩
    exact (normalizerHom_range_iff (hω := h) (hψ := P.law) y).mp (by rw [r]; trivial)
  intro s
  refine ⟨s.abelian,s.normal,top_unique ?_⟩
  intro q _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ q
  exact (normalizerHom_range_iff x).mpr (s.invariant x.val).2

/-- For a normal subgroup, the normalizer quotient is the ordinary quotient. -/
def normalizerQuotient [P.H.Normal] :
    (N) ⧸ P.H.subgroupOf (N) ≃* G ⧸ P.H := by
  let f := (QuotientGroup.mk' P.H).comp (N).subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective P.H q
    exact ⟨⟨x,by rw [normalizer_eq_top]; trivial⟩,rfl⟩
  have hk : f.ker = P.H.subgroupOf (N) := by
    ext x
    exact MonoidHom.mem_ker.trans (QuotientGroup.eq_one_iff x.val)
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

variable {P}

/-- The character extension with the full quotient G/H. -/
def Admissible.extension (s : P.Admissible) :
    letI := s.normal
    GroupExtension (P.H →* kˣ) (U) (G ⧸ P.H) := by
  let := s.normal
  let e := P.normalizerQuotient
  have r := ((P.pointed_dual_iff).mpr s)
  have sur := MonoidHom.range_eq_top.mp ((pointed_iff.mp r).2.2)
  exact {
    inl := characterHom
    rightHom := e.toMonoidHom.comp (B)
    inl_injective := characterHom_injective
    rightHom_surjective := e.surjective.comp sur
    range_inl_eq_ker_rightHom := by
      rw [character_range_eq_ker]
      ext x
      simp [MonoidHom.mem_ker] }

end CatLib.TwistedGradedVec.SubgroupDatum
