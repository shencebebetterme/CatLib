/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:31:06 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SignedIndicator
public import CatLib.LinearAlgebra.TraceDivisibility
public import CatLib.Modular.TwistPeriod

/-! # Tensor powers and the negative twist sector

For a spherical fusion category the traces of every winding lie in the
field of the center twist level. A central source with twist minus the
identity therefore gives multiplicity spaces whose dimensions tend to
zero 2-adically. The bound depends only on the spherical category.

This proves the rotation argument at two in Lemma 4.2 of *Grothendieck
rings of complex fusion categories: rank 5* (Hexagon 2611.00986v3).
-/

@[expose] public section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    (p : PivotalStructure D) (sp : p.IsSpherical)

/-- On the negative twist sector a full turn acts as minus the identity. -/
theorem generalizedRotation_pow_of_negative_twist (Y : Center D)
    (hY : (centerBraidingTwist p).θ.hom.app Y = (-1 : ℂ) • 𝟙 Y) (X : D) (m : ℕ) :
    generalizedRotationLinear ℂ Y p X m ^ (m+1) = -1 := by
  have inv : (centerBraidingTwist p).θ.inv.app Y = (-1 : ℂ) • 𝟙 Y := by
    have h := (centerBraidingTwist p).θ.inv_hom_id_app Y
    rw [hY, Linear.comp_smul, neg_one_smul] at h
    change -((centerBraidingTwist p).θ.inv.app Y ≫ 𝟙 Y) = 𝟙 Y at h
    simpa using congrArg Neg.neg h
  simpa only [neg_one_smul] using
    generalizedRotationLinear_pow_of_scalar ℂ Y p (centerBraidingTwist p)
      (centerBraidingTwist_induced p) X m (-1) (by rw [inv]; rfl)

include sp

/-- If a specified power of a full turn acts by minus one, the dimensions
of these multiplicity spaces tend to zero 2-adically. -/
theorem exists_two_pow_dvd_of_turn :
    ∃ v : ℕ, ∀ (Y : Center D) (t : ℕ),
      (∀ (X : D) (m : ℕ), (generalizedRotationLinear ℂ Y p X m ^ (m+1)) ^ t = -1) →
      ∀ (X : D) (n : ℕ), 2^(n-v) ∣ Module.finrank ℂ (Y.1 ⟶ tensorPowerObject X (2^n)) := by
  classical
  let : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass D)
  let := fusionCategory_center ℂ D
  let : Finite (SimpleClass (Center D)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center D))
  let r := ribbonCenterOfSpherical ℂ p sp
  let N := ribbonTwistLevelOver ℂ r
  have period := (ribbonTwistLevelOver_dvd_iff ℂ r N).mp dvd_rfl
  obtain ⟨v,b,hb,level⟩ := Nat.exists_eq_two_pow_mul_odd (show N ≠ 0 from
    (ribbonTwistLevelOver_pos ℂ r).ne')
  refine ⟨v,?_⟩
  intro Y t hY X n
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^n ≠ 0 from pow_ne_zero n (by decide))
  rw [hm]
  apply Module.End.two_pow_dvd_finrank_of_trace_mem (E := generalizedRotationLinear ℂ Y p X m ^ t) hb
  · rw [pow_right_comm,hm]
    exact hY X m
  · intro j
    rw [← pow_mul]
    have mem := signedIndicator_mem_twistField p r (centerBraidingTwist_induced p)
      sp period Y X ((m+1:ℕ):ℤ) ((t*j:ℕ):ℤ)
    change centralWindingTrace p r _ Y X m ((t*j:ℕ):ℤ) ∈ indicatorValueField ℂ N at mem
    rw [centralWindingTrace,zpow_natCast,Units.val_pow_eq_pow_val,centralRotationUnit_val,level] at mem
    exact mem

/-- A single exponent works for every central source with twist minus
the identity, every ordinary object and every power of two. -/
theorem exists_uniform_two_pow_dvd_finrank_tensorPower :
    ∃ v : ℕ, ∀ Y : Center D, (centerBraidingTwist p).θ.hom.app Y = (-1 : ℂ) • 𝟙 Y →
      ∀ (X : D) (n : ℕ), 2^(n-v) ∣ Module.finrank ℂ (Y.1 ⟶ tensorPowerObject X (2^n)) := by
  obtain ⟨v,dvd⟩ := exists_two_pow_dvd_of_turn p sp
  refine ⟨v,fun Y h => dvd Y 1 ?_⟩
  intro X m
  rw [pow_one]
  exact generalizedRotation_pow_of_negative_twist p Y h X m

/-- The multiplicities `[X^(2^n) : F Y]` tend to zero 2-adically in the
sense of Hom-space dimensions, even for a nonsimple central source. -/
theorem exists_two_pow_dvd_finrank_tensorPower (Y : Center D)
    (hY : (centerBraidingTwist p).θ.hom.app Y = (-1 : ℂ) • 𝟙 Y) :
    ∃ v : ℕ, ∀ (X : D) (n : ℕ),
      2^(n-v) ∣ Module.finrank ℂ (Y.1 ⟶ tensorPowerObject X (2^n)) := by
  obtain ⟨v,h⟩ := exists_uniform_two_pow_dvd_finrank_tensorPower p sp
  exact ⟨v,h Y hY⟩

end CatLib.FusionCenter
