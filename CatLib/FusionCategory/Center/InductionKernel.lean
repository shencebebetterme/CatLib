/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:08:17 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionClasses
public import CatLib.FusionCategory.Center.UnitLiftExact
public import CatLib.TensorCategory.InnerAutomorphism
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Inner tensor autoequivalences and the kernel of induction

The homomorphisms from tensor automorphisms of the identity to
invertibles of the center, then to invertibles of the base, tensor
autoequivalences and braided autoequivalences of the center are exact.
The last kernel computation uses central epimorphic covers. It works for
finite tensor categories over algebraically closed fields in arbitrary
characteristic, without semisimplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorAutEquivClass CentralEnd.Inner
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

instance FusionCenter.forgetUnits_range_normal (C : Type*) [Category* C] [MonoidalCategory C] :
    (forgetUnits C).range.Normal :=
  Subgroup.normal_of_le_center (forgetUnits_range_le_center C)

section
variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An inner functor is trivial exactly on classes coming from the center. -/
theorem FusionCenter.forgetUnits_exact :
    Function.MulExact (forgetUnits C) (innerHom k C) := by
  intro u
  obtain ⟨X,h,rfl⟩ := IsTensorInvertible.exists_rep u
  exact (innerHom_eq_one_iff k h).trans (mem_forgetUnits_range_iff h).symm

theorem innerHom_ker : (innerHom k C).ker = (forgetUnits C).range :=
  MonoidHom.mulExact_iff.mp (forgetUnits_exact k C)

/-- The quotient of invertible classes by central lifts acts faithfully
by inner tensor autoequivalences. -/
def innerEquiv :
    (Skeleton C)ˣ ⧸ (forgetUnits C).range ≃* (innerHom k C).range :=
  (QuotientGroup.quotientMulEquivOfEq (innerHom_ker k C).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

end

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [FiniteTensorCategory k C]

/-- Over a finite tensor category, the kernel of induction consists
precisely of the classes of conjugations. -/
theorem innerHom_exact : Function.MulExact (innerHom k C) (inductionHom k C) := by
  intro a
  constructor
  · refine Quotient.inductionOn a fun F h => ?_
    obtain ⟨w,hw⟩ := (induce_eq_one_iff k F.functor).mp h
    obtain ⟨m,hm,s⟩ := crossing_of_trivial_lift (k := k) F.functor w
    exact ⟨hm.classOf,(innerHom_eq_iff k hm F).mpr s⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨m,hm,rfl⟩ := IsTensorInvertible.exists_rep u
    rw [innerHom_classOf,inductionHom_of]
    exact (induce_eq_one_iff k (hm.inner k).functor).mpr hm.conjugation_forget

theorem inductionHom_ker : (inductionHom k C).ker = (innerHom k C).range :=
  MonoidHom.mulExact_iff.mp (innerHom_exact k C)

instance innerHom_range_normal : (innerHom k C).range.Normal := by
  rw [← inductionHom_ker]
  infer_instance

/-- The group of outer tensor autoequivalences is canonically the
subgroup of induced braided autoequivalences of the center. -/
def outerEquivInduction :
    TensorAutEquivClass k C ⧸ (innerHom k C).range ≃* (inductionHom k C).range :=
  (QuotientGroup.quotientMulEquivOfEq (inductionHom_ker k C).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

theorem inductionHom_injective_iff :
    Function.Injective (inductionHom k C) ↔ Function.Surjective (forgetUnits C) := by
  rw [← MonoidHom.ker_eq_bot_iff,inductionHom_ker,MonoidHom.range_eq_bot_iff,
    ← MonoidHom.ker_eq_top_iff,innerHom_ker,MonoidHom.range_eq_top]

theorem inductionHom_injective_iff_halfBraiding :
    Function.Injective (inductionHom k C) ↔
      ∀ X : C, IsTensorInvertible X → Nonempty (HalfBraiding X) := by
  rw [inductionHom_injective_iff]
  constructor
  · exact fun surj _ h => (mem_forgetUnits_range_iff h).mp (surj _)
  intro h u
  obtain ⟨X,hX,rfl⟩ := IsTensorInvertible.exists_rep u
  exact (mem_forgetUnits_range_iff hX).mpr (h _ hX)

/-- The ambiguity in reconstructing a tensor autoequivalence from its
induced braided class is precisely a postcomposition by conjugation. -/
theorem inductionHom_eq_iff (F G : LinearTensorAutoequivalence k C) :
    inductionHom k C (of F) = inductionHom k C (of G) ↔
      ∃ (m : C) (h : IsTensorInvertible m), MonoidallyIsomorphic (F.functor ⋙ h.conjugation) G.functor := by
  rw [eq_comm,← div_eq_one,← map_div,innerHom_exact]
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨m,h,rfl⟩ := IsTensorInvertible.exists_rep u
    rw [innerHom_classOf,eq_div_iff_mul_eq',of_mul,of_eq_iff] at e
    exact ⟨m,h,e⟩
  · rintro ⟨m,h,e⟩
    refine ⟨h.classOf,?_⟩
    rw [innerHom_classOf,eq_div_iff_mul_eq',of_mul,of_eq_iff]
    exact e

end CatLib
