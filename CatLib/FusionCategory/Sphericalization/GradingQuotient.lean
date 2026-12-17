/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:07:25 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.MarkedGrading
public import CatLib.FusionCategory.Sphericalization.GradingEquivalence
public import CatLib.GroupTheory.AbelianizationQuotient
public import Mathlib.Algebra.Exact.Basic

/-! # The grading quotient of the sphericalization

The two lifts of a simple have the same degree in a grading that kills
the sign. The sum of the two signed multiplicities recovers the ordinary
fusion coefficient, so these common degrees give a grading downstairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory GrothendieckRing
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "d" => semisimpleUniversalGrading ℂ (Cover C)
local notation "u" => semisimpleUniversalGrading ℂ C
local notation "L" => simpleClasses C

private theorem cover_coeff_iff (a b c : Bool) (i j k : SimpleClass C) :
    (compositionPositiveBasis (C := Cover C) ℂ).coeff (L (a,i)) (L (b,j)) (L (c,k)) ≠ 0 ↔
      signMultiplicity C (a ^^ b ^^ c) i j k ≠ 0 := by
  rw [composition_ne_iff_fusion, fusionMultiplicity_congr ℂ (signedObjectIso C a i)
    (signedObjectIso C b j) (signedObjectIso C c k), cover_multiplicity]

/-- Pull the universal degrees of the underlying category back to both lifts. -/
def forgetGrading : SemisimpleGrading ℂ (Cover C) (semisimpleUniversalGradingGroup ℂ C) where
  degree X := (u).degree ((L).symm X).2
  mul_degree X Y Z h := by
    obtain ⟨⟨a, i⟩, rfl⟩ := (L).surjective X
    obtain ⟨⟨b, j⟩, rfl⟩ := (L).surjective Y
    obtain ⟨⟨c, k⟩, rfl⟩ := (L).surjective Z
    simp only [Equiv.symm_apply_apply]
    apply (u).mul_degree
    rw [composition_ne_iff_fusion, ← signMultiplicity_add]
    rw [cover_coeff_iff] at h
    cases hsign : a ^^ b ^^ c <;> rw [hsign] at h <;> omega

/-- The homomorphism of universal groups induced by the forgetful functor. -/
def forgetDegree : markedGroup C →* semisimpleUniversalGradingGroup ℂ C :=
  (forgetGrading C).lift _

@[simp] theorem forgetDegree_apply (b : Bool) (i : SimpleClass C) :
    forgetDegree C ((d).degree (L (b,i))) = (u).degree i := by
  refine ((forgetGrading C).lift_degree _ (L (b,i))).trans ?_
  simp [forgetGrading]

@[simp] theorem forgetDegree_sign : forgetDegree C (signDegree C) = 1 := by
  rw [signDegree, forgetDegree_apply]
  exact universalDegree_of_unit (fusionUnitClassRepIso ℂ)

theorem forgetDegree_surjective : Function.Surjective (forgetDegree C) := by
  intro g
  obtain ⟨i, rfl⟩ := semisimpleUniversalGrading_faithful ℂ (IsMultifusionCategory.semisimple ℂ) g
  exact ⟨_, forgetDegree_apply C false i⟩

section Descent
variable {K : Type*} [Group K] (φ : markedGroup C →* K) (h : φ (signDegree C) = 1)
include h

theorem degree_eq_of_sign_eq_one (b : Bool) (i : SimpleClass C) :
    φ ((d).degree (L (b,i))) = φ ((d).degree (L (false,i))) := by
  cases b with
  | false => rfl
  | true =>
    exact (congrArg φ (degree_opposite C false i).1).trans
      (by rw [map_mul, h, one_mul])

/-- Any homomorphism killing the sign factors through the ordinary universal group. -/
theorem exists_comp_forgetDegree :
    ∃ ψ : semisimpleUniversalGradingGroup ℂ C →* K, ψ.comp (forgetDegree C) = φ := by
  let δ : SemisimpleGrading ℂ C K := {
    degree i := φ ((d).degree (L (false,i)))
    mul_degree i j k hn := by
      rw [composition_ne_iff_fusion, ← signMultiplicity_add] at hn
      obtain ⟨c, hc⟩ : ∃ c, signMultiplicity C c i j k ≠ 0 := by
        by_contra! he
        exact hn (by rw [he, he, zero_add])
      rw [← degree_eq_of_sign_eq_one C φ h c k, ← map_mul]
      exact congrArg φ ((d).mul_degree _ _ _
        ((cover_coeff_iff C false false c i j k).mpr (by simpa using hc))) }
  refine ⟨δ.lift _, MonoidHom.ext fun g => ?_⟩
  obtain ⟨X, rfl⟩ := degree_surjective C g
  obtain ⟨⟨b, i⟩, rfl⟩ := (L).surjective X
  rw [MonoidHom.comp_apply, forgetDegree_apply]
  exact (δ.lift_degree _ i).trans (degree_eq_of_sign_eq_one C φ h b i).symm

end Descent

theorem sign_zpowers_le_center :
    Subgroup.zpowers (signDegree C) ≤ Subgroup.center (markedGroup C) :=
  Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr fun g => (signDegree_commute C g).symm)

instance sign_zpowers_normal : (Subgroup.zpowers (signDegree C)).Normal :=
  Subgroup.normal_of_le_center (sign_zpowers_le_center C)

theorem forgetDegree_ker : (forgetDegree C).ker = Subgroup.zpowers (signDegree C) := by
  let q := QuotientGroup.mk' (Subgroup.zpowers (signDegree C))
  obtain ⟨ψ, hψ⟩ := exists_comp_forgetDegree C q
    ((QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _))
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (forgetDegree_sign C))
  intro g hg
  change forgetDegree C g = 1 at hg
  apply (QuotientGroup.eq_one_iff _).mp
  change q g = 1
  rw [← hψ, MonoidHom.comp_apply, hg, map_one]

/-- The homomorphism from the order-two group determined by the sign degree.
It can be trivial. -/
def signDegreeHom : Multiplicative (ZMod 2) →* markedGroup C where
  toFun x := signDegree C ^ x.toAdd.val
  map_one' := by change signDegree C ^ (0 : ZMod 2).val = 1; simp
  map_mul' x y := by
    change signDegree C ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (signDegree_sq C), pow_add]

theorem signDegreeHom_one : signDegreeHom C (Multiplicative.ofAdd 1) = signDegree C := by
  change signDegree C ^ (1 : ZMod 2).val = _
  rw [ZMod.val_one, pow_one]

theorem grading_exact : Function.MulExact (signDegreeHom C) (forgetDegree C) := by
  rw [MonoidHom.mulExact_iff, forgetDegree_ker]
  refine le_antisymm (Subgroup.zpowers_le.mpr ⟨_, signDegreeHom_one C⟩) ?_
  rintro _ ⟨x, rfl⟩
  exact Subgroup.npow_mem_zpowers (signDegree C) x.toAdd.val

/-- The ordinary universal group is the quotient by the sign degree. -/
def gradingQuotient : markedGroup C ⧸ Subgroup.zpowers (signDegree C) ≃*
    semisimpleUniversalGradingGroup ℂ C :=
  QuotientGroup.liftEquiv _ (forgetDegree_surjective C) (forgetDegree_ker C).symm

/-- Carry the quotient description of the ordinary universal grading group
through an isomorphism of marked groups. -/
def gradingEquivOfSurjection {G H : Type*} [Group G] [Group H]
    (e : markedGroup C ≃* G) (π : G →* H) (surj : Function.Surjective π)
    (ker : π.ker = Subgroup.zpowers (e (signDegree C))) : semisimpleUniversalGradingGroup ℂ C ≃* H := by
  let f := π.comp e.toMonoidHom
  have eq : Subgroup.zpowers (signDegree C) = f.ker := by
    ext x
    change x ∈ Subgroup.zpowers (signDegree C) ↔ e x ∈ π.ker
    rw [ker, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    simp only [← map_zpow, e.injective.eq_iff]
  exact (gradingQuotient C).symm.trans
    (QuotientGroup.liftEquiv _ (surj.comp e.surjective) eq)

/-- The corresponding quotient of the marked abelian group. -/
def abelianGradingQuotient : Abelianization (markedGroup C) ⧸ Subgroup.zpowers (signMark C) ≃*
    Abelianization (semisimpleUniversalGradingGroup ℂ C) :=
  abelianizationQuotientZpowers (forgetDegree_surjective C) (forgetDegree_ker C)

/-- With trivial ordinary grading, the sign generates the marked group.
If the sign is a commutator class, the marked group itself is trivial. -/
theorem markedGroup_subsingleton [Subsingleton (semisimpleUniversalGradingGroup ℂ C)]
    (hz : signDegree C ∈ commutator (markedGroup C)) : Subsingleton (markedGroup C) := by
  have top : Subgroup.zpowers (signDegree C) = ⊤ := by
    rw [← forgetDegree_ker, eq_top_iff]
    exact fun g _ => show forgetDegree C g = 1 from Subsingleton.elim _ _
  have center := sign_zpowers_le_center C
  rw [top, top_le_iff] at center
  rw [(commutator_eq_bot_iff_center_eq_top _).mpr center, Subgroup.mem_bot] at hz
  have one (g : markedGroup C) : g = 1 := by
    have hg : g ∈ Subgroup.zpowers (signDegree C) := by rw [top]; exact Subgroup.mem_top _
    rwa [Subgroup.zpowers_eq_bot.mpr hz, Subgroup.mem_bot] at hg
  exact ⟨fun g k => (one g).trans (one k).symm⟩

end CatLib.BalancedCover
