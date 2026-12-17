/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:02:34 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryCochain
public import CatLib.Models.GradedVec.Twist.EtaleClassification

/-! # Circle-valued parameters for the connected étale classification

Renormalize the graded point rather than changing the algebra. Averaging
the logarithmic modulus of its product coefficients gives a new point
whose multiplication and transport coefficients belong to U(1).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center

namespace GradedPoint
section
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {L : Center (TwistedGradedVec ω h)} [MonObj L]
  (B : GradedPoint L) (s : G → kˣ)

/-- The change χ'_a = s(a)χ_a replaces γ(a,b) by γ(a,b)s(ab)/(s(a)s(b)). -/
def rescale : GradedPoint L where
  eval a := (s a : k) • B.eval a
  weight a b := B.weight a b * s (a*b) / (s a * s b)
  unit := by
    rw [LinearMap.smul_apply,smul_eq_mul,B.unit,← Units.val_mul]
    apply congrArg Units.val
    simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]
  unit_symm a := by rw [B.unit_symm,one_mul,mul_one,mul_comm (s 1)]
  mul := by
    intro a b t p v w
    subst t
    simp only [LinearMap.smul_apply,smul_eq_mul,B.mul,Units.val_div_eq_div_val,Units.val_mul]
    field_simp

theorem support_rescale [Finite G] : (B.rescale s).support = B.support := by
  ext a
  simp only [mem_support,rescale,LinearMap.smul_apply,smul_eq_mul,mul_ne_zero_iff]
  exact exists_congr fun _ => and_iff_right (s a).ne_zero

end

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
  {h : IsAssociatorCocycle ω} {L : Center (TwistedGradedVec ω h)} [MonObj L]
  (B : GradedPoint L)

/-- A positive gauge on the support, extended by one to all degrees. -/
def unitaryGauge (a : G) : ℂˣ :=
  if ha : a ∈ B.support then
    positiveUnit (IsSubgroupAlgebraCochain.rowMean (F := B.support)
      (fun u v => B.weight u v) ⟨a,ha⟩)
  else 1

theorem rescale_isUnitary [IsCommMonObj L] (n : IsNormalizedAssociator ω)
    (u : IsUnitaryAssociator ω) : ((B.rescale B.unitaryGauge).datum n).IsUnitary := by
  apply TwistedEtaleDatum.isUnitary_of_gamma _ u
  intro a b
  have ha : a.val ∈ B.support := (B.support_rescale B.unitaryGauge) ▸ a.property
  have hb : b.val ∈ B.support := (B.support_rescale B.unitaryGauge) ▸ b.property
  change ‖((B.weight a b * B.unitaryGauge (a.val*b.val) /
    (B.unitaryGauge a * B.unitaryGauge b) : ℂˣ) : ℂ)‖ = 1
  rw [unitaryGauge,dite_eq_left (B.support.mul_mem ha hb),unitaryGauge,dite_eq_left ha,
    unitaryGauge,dite_eq_left hb]
  exact B.cochain.rescale_unitary u ⟨a,ha⟩ ⟨b,hb⟩

end GradedPoint

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

include n in
/-- For |ω| = 1 the classification may be taken with γ : F² → U(1) and
ε : H × F → U(1), with the same isomorphism type of algebra in the center. -/
theorem connectedEtale_iff_unitaryDatum (u : IsUnitaryAssociator ω)
    (L : Mon (Center (TwistedGradedVec ω h))) :
    IsConnectedEtaleAlgebraObject ℂ L.X ↔
      ∃ P : TwistedEtaleDatum ω, P.IsUnitary ∧ Nonempty (L ≅ P.algebra h n) := by
  constructor
  · intro hL
    let := hL.1.1
    obtain ⟨B⟩ := nonempty_gradedPoint n hL
    exact ⟨_,B.rescale_isUnitary n u,⟨gradedPointIso h n L hL (B.rescale B.unitaryGauge)⟩⟩
  · rintro ⟨P,_,e⟩
    exact (connectedEtale_iff_datum h n L).mpr ⟨P,e⟩

end CatLib.TwistedGradedVec
