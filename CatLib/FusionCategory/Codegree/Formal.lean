/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:58:21 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Orbit
public import CatLib.FusionCategory.Dimension.IntrinsicCodegree
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees

/-! # Formal codegrees without rational integer divisors -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped TensorProduct Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {f y : ℂ}
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "R" => ℂ ⊗[ℤ] (fusionMatrixAlgebra (C := C) ℂ)

/-- Data extracted from a formal codegree. This formulation is independent of
the universe of the representing vector space. -/
structure Witness (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (f : ℂ) : Prop where
  dn : IsDNumber f
  ne : f ≠ 0
  data : ∃ d : ℕ, 0 < d ∧ ∃ p : ℂ ⊗[ℤ] (fusionMatrixAlgebra (C := C) ℂ), Block p ∧
    (fusionBasedRingData ℂ).complexTrace p = (d:ℂ) / f ∧ (LinearBlock p ↔ d = 1)

theorem of_representation {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : GrothendieckRing C →+* Module.End ℂ V)
    (irr : IsIrreducibleFusionRepresentation ρ) : Witness C (representationCodegree ρ) := by
  let ψ := ρ.comp (grothendieckFusionEquiv ℂ).symm.toRingHom
  have e (i : SimpleClass C) : ψ ((B).basis i) = ρ (GrothendieckRing.of i.rep) := by
    change ρ ((grothendieckFusionEquiv ℂ).symm (fusionClassBasis ℂ i)) = _
    rw [← fusionObjectClass_rep,← grothendieckFusionEquiv_of,RingEquiv.symm_apply_apply]
  have eq : formal (B) ψ = representationCodegree ρ := by
    unfold formal representationCodegree
    simp only [e]
    rfl
  obtain ⟨ne,z⟩ := support (B) ψ (by simpa only [e,IsIrreducibleFusionRepresentation] using irr)
  rw [eq] at ne z
  exact ⟨representationCodegree_isDNumber ρ irr,ne,_,Module.finrank_pos,z⟩

theorem of_character (χ : GrothendieckRing C →+* ℂ) : Witness C (dualCodegree χ) := by
  let ρ : GrothendieckRing C →+* Module.End ℂ ℂ := (algebraMap ℂ (Module.End ℂ ℂ)).comp χ
  have irr : IsIrreducibleFusionRepresentation ρ := by
    intro U _
    exact eq_bot_or_eq_top U
  have e (x : GrothendieckRing C) : LinearMap.trace ℂ ℂ (ρ x) = χ x := by
    change LinearMap.trace ℂ ℂ (χ x • 1) = _
    rw [map_smul,LinearMap.trace_one]
    simp
  have eq : representationCodegree ρ = dualCodegree χ := by
    simp [representationCodegree,e,dualCodegree,mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let e : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) :=
      @SimpleClass.repOfIso _ _ _ (i.repᘁ : C) (simple_rightDual ℂ i.rep)
    rw [GrothendieckRing.of_iso e]
  rw [← eq]
  exact of_representation ρ irr

namespace Witness

theorem orbit (h : Witness C f) [FiniteDimensional ℚ ℚ⟮f⟯] :
    ∃ d : ℕ, Nonempty (Orbit (B) f d) := by
  obtain ⟨d,hd,p,bp,tp,lp⟩ := h.data
  exact ⟨d,Orbit.exists_orbit h.dn h.ne hd bp tp lp.mpr⟩

theorem transitive (h : Witness C f) (sm : SmallPowers f 1) (g : Witness C y) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ f = y := by
  let := IntermediateField.adjoin.finiteDimensional (h.dn.choose.tower_top (A := ℚ))
  obtain ⟨d,⟨P⟩⟩ := h.orbit
  obtain ⟨n,_,p,bp,tp,lp⟩ := g.data
  exact P.conjugate (fusionBasedRingData_isFusion ℂ).2 sm bp tp lp.mp

theorem rank (h : Witness C f) (sm : SmallPowers f 1) :
    Fintype.card (SimpleClass C) = degree f := by
  let := IntermediateField.adjoin.finiteDimensional (h.dn.choose.tower_top (A := ℚ))
  obtain ⟨d,⟨P⟩⟩ := h.orbit
  exact P.rank (fusionBasedRingData_isFusion ℂ).2 sm

theorem commutative (h : Witness C f) (sm : SmallPowers f 1) (x y : GrothendieckRing C) :
    x*y = y*x := by
  let := IntermediateField.adjoin.finiteDimensional (h.dn.choose.tower_top (A := ℚ))
  obtain ⟨d,⟨P⟩⟩ := h.orbit
  apply (grothendieckFusionEquiv ℂ).injective
  rw [map_mul,map_mul]
  exact P.comm (fusionBasedRingData_isFusion ℂ).2 sm _ _

theorem large_prime_power (h : Witness C f) (deg : 1 < degree f) :
    ∃ p : ℕ, p.Prime ∧ degree f ≤ 2 * (absNorm f).factorization p := by
  let := IntermediateField.adjoin.finiteDimensional (h.dn.choose.tower_top (A := ℚ))
  obtain ⟨d,⟨P⟩⟩ := h.orbit
  by_contra! bad
  exact P.large_power (fusionBasedRingData_isFusion ℂ).2 deg bad

theorem degree_le_two (h : Witness C f) (sq : Squarefree (absNorm f)) : degree f ≤ 2 := by
  by_contra! bad
  obtain ⟨p,_,e⟩ := h.large_prime_power (by omega)
  have one := (Nat.squarefree_iff_factorization_le_one sq.ne_zero).mp sq p
  omega

end Witness

theorem of_perron : Witness C (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let ψ := Complex.ofRealHom.comp χ
  have eq : dualCodegree ψ = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [dualCodegree,ψ,ModularDimension.character_rightDual χ pos,pow_two]
  exact eq ▸ of_character ψ

/-- Schopieray, Theorem 4.4. The starting representation may have arbitrary dimension. -/
theorem indivisible (h : Witness C f) (no : ∀ m : ℕ, 2 ≤ m → ¬ IsIntegral ℤ (f / (m:ℂ))) :
    (∀ y, Witness C y → ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ f = y) ∧
    Fintype.card (SimpleClass C) = degree f ∧ ∀ x y : GrothendieckRing C, x*y = y*x := by
  have sm := (indivisible_iff h.dn h.ne).mp no
  exact ⟨fun _ => h.transitive sm,h.rank sm,h.commutative sm⟩

end CatLib.Codegree
