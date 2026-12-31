/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:17:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedParameter

/-! # Residues at horizontal points of finite covers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable [IsAlgClosed k] [Finite G]

theorem constants.bounded_residue (h : constants k U) (small : U.valuation t < 1)
    (gal : Over ρ (fixedField k (pt t))) (hx : x ∈ bounded ρ U) (m : x ∈ U) :
    residue U ⟨x,m⟩ ∈ h.map.range := by
  let D := bounded ρ U ⊓ invariants ρ
  let i : D →+* U := Subring.inclusion (inf_le_left.trans bounded_le)
  let f := (residue U).comp i
  have le : ∀ d : D, f d ∈ h.map.range := fun d =>
    h.rational_residue small ((gal.fixed _).mp d.2.2) (bounded_le d.2.1)
  let e := RingEquiv.ofBijective h.map.rangeRestrict
    ⟨h.map.rangeRestrict.injective,h.map.rangeRestrict_surjective⟩
  let φ := e.symm.toRingHom.comp (f.codRestrict _ le)
  have q : h.map.comp φ = f := RingHom.ext fun d => congrArg Subtype.val
    (e.apply_symm_apply (f.codRestrict _ le d))
  have : Finite (bounded_stable (ρ := ρ) (W := U)).action.range :=
    Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  have a : D.subtype.IsIntegralElem x := bounded_stable.integral inf_le_left rfl hx
  have b : f.IsIntegralElem (residue U ⟨x,m⟩) :=
    (RingHom.IsIntegralElem.of_map (f := i) (x := (⟨x,m⟩ : U)) U.subtype_injective a).map (residue U)
  rw [← q] at b
  let _ := h.map.toAlgebra
  have j : IsIntegral k (residue U ⟨x,m⟩) := RingHom.IsIntegralElem.of_comp b
  obtain ⟨z,eq⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k (ResidueField U))).2 ⟨_,j⟩
  exact ⟨z,congrArg Subtype.val eq⟩

theorem constants.all_residues (h : constants k U) (small : U.valuation t < 1)
    (gal : Over ρ (fixedField k (pt t))) : Surjective h.map := by
  intro a
  obtain ⟨x,rfl⟩ := residue_surjective a
  obtain ⟨c,hc,v,b⟩ := ((h.divisor small).many gal.constants).shift x.val
  have r : U.valuation (x.val+c) = 1 := le_antisymm ((U.valuation.map_add _ _).trans
    (max_le ((U.valuation_le_one_iff _).mpr x.2) v.le)) (by simpa using b 1)
  have m : (x.val+c)⁻¹ ∈ bounded ρ U := bounded_iff.mpr fun g => by
    rw [map_inv₀,map_add,hc g,← U.valuation_le_one_iff,map_inv₀]
    exact inv_le_one_of_one_le₀ (b g)
  have n : x.val/(x.val+c) ∈ bounded ρ U := bounded_iff.mpr fun g => by
    rw [map_div₀,map_add,hc g]
    exact (U.valuation_le_one_iff _).mp (shifted (b g) v)
  let z : U := ⟨_,bounded_le m⟩
  obtain ⟨i,hi⟩ := h.bounded_residue small gal m (bounded_le m)
  obtain ⟨j,hj⟩ := h.bounded_residue small gal n (bounded_le n)
  have nz : residue U z ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr
    ((U.valuation_eq_one_iff _).mpr (by change U.valuation (x.val+c)⁻¹ = 1; rw [map_inv₀,r,inv_one]))
  refine ⟨j/i,?_⟩
  rw [map_div₀,hj,hi,div_eq_iff nz,← map_mul]
  exact congrArg (residue U) (Subtype.ext (div_eq_mul_inv _ _))

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
