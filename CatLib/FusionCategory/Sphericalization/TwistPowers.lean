/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.IndicatorSpherical

/-! # Complex conjugation of central twist moments -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib CatLib.FusionCenter
open scoped ComplexConjugate
namespace CatLib

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
  [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

/-- For every object in the spherical ribbon center, the traces of the
positive and negative powers of the twist are complex conjugates. -/
theorem conj_center_twist_pow (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (Z : Center C) (n : ℕ) :
    conj (ribbonTrace ℂ r Z ((End.of (r.θ.hom.app Z) ^ n).asHom)) =
      ribbonTrace ℂ r Z ((End.of (r.θ.inv.app Z) ^ n).asHom) := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  have components (Y : Center C) : ((End.of r.θ.inv ^ n).asHom).app Y =
      (End.of (r.θ.inv.app Y) ^ n).asHom := by induction n <;> simp_all [pow_succ]
  have trace := ribbonTrace_sum_simples ℂ r ((End.of r.θ.inv ^ n).asHom) Z
  simp_rw [components] at trace
  rw [ribbonTrace_twist_pow, trace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let z := twistScalar ℂ r i
  have hf := twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)
  obtain ⟨m, hm, eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hinv : r.θ.inv.app i.rep = conj z • 𝟙 i.rep := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one eq hm.ne')]
    apply (cancel_mono (r.θ.hom.app i.rep)).mp
    rw [Iso.inv_hom_id_app, ← twistScalar_smul_id ℂ r i, Linear.smul_comp]
    change 𝟙 i.rep = z⁻¹ • (𝟙 i.rep ≫ (z • 𝟙 i.rep))
    simp [smul_smul, show z ≠ 0 from hf.isUnit.ne_zero]
  have hd : conj (ribbonTrace ℂ r i.rep (𝟙 i.rep)) = ribbonTrace ℂ r i.rep (𝟙 i.rep) := by
    rw [centerDimension_eq_pivotalDimension p r ht]
    exact sphericalDimension_real p hs _
  rw [hinv]
  change _ = _ * ribbonTrace ℂ r i.rep (((conj z • (1 : End i.rep)) ^ n).asHom)
  rw [smul_pow, one_pow]
  change _ = _ * ribbonTrace ℂ r i.rep ((conj z)^n • 𝟙 i.rep)
  rw [map_smul, smul_eq_mul, map_mul, map_mul, map_pow, map_natCast, hd, mul_assoc]

end CatLib
