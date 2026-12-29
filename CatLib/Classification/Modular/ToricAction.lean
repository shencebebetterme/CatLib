/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:37 +08:00
-/
module

public import CatLib.Classification.Modular.ToricExchange
public import CatLib.FusionCategory.Pointed.SimpleAction
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization

/-! # The two braided autoequivalences of the toric code

Up to monoidal natural isomorphism the image of the electric algebra
determines the entire autoequivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Toric
open CategoryTheory PointedBraiding BraidedAutEquivClass
open Label (toric)
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (E : LinearBraidedEquivalence ℂ toric.Model C)
include E

theorem auto_cases (a : BraidedAutEquivClass ℂ C) :
    a = 1 ∨ a = of (exchange E) := by
  let := faithful_on_pointed_simples (k := ℂ) (toric.pointed_of_equivalence E)
  refine Quotient.inductionOn a ?_
  intro F
  obtain ⟨u, f, h⟩ := simple_isometry_of_equivalence (toric.imageGroup E)
    (toric.imageGroup E) (toric.imageSelf E) (toric.imageSelf E) F
  rcases isometry_cases u h with rfl | rfl
  · left
    apply FaithfulSMul.eq_of_smul_eq_smul (α := SimpleClass C)
    intro i
    obtain ⟨g, rfl⟩ := toric.imageIndex_surjective E i
    rw [one_smul]
    exact toric.index_map E F (MulEquiv.refl _) f g
  · right
    apply FaithfulSMul.eq_of_smul_eq_smul (α := SimpleClass C)
    intro i
    obtain ⟨g, rfl⟩ := toric.imageIndex_surjective E i
    exact (toric.index_map E F swap f g).trans (exchange_simple E g).symm

@[simp] theorem exchange_ne_one : of (exchange E) ≠ 1 := by
  intro h
  apply distinct E
  rw [← exchange_electric E, ← of_smul_condensable, h, one_smul]

theorem card_braided : Nat.card (BraidedAutEquivClass ℂ C) = 2 :=
  (Nat.card_eq_two_iff' 1).mpr ⟨of (exchange E), exchange_ne_one E, fun a h =>
    (auto_cases E a).resolve_left h⟩

theorem faithful_electric :
    Function.Injective (fun a : BraidedAutEquivClass ℂ C => a • electric E) := by
  intro a b h
  rcases auto_cases E a with rfl | rfl <;> rcases auto_cases E b with rfl | rfl <;>
    first | rfl | simp [distinct E, (distinct E).symm] at h

theorem faithful_condensable :
    FaithfulSMul (BraidedAutEquivClass ℂ C) (CondensableAlgebraClass ℂ C) :=
  ⟨fun h => faithful_electric E (h (electric E))⟩

theorem exchanges_iff (F : LinearBraidedEquivalence ℂ C C) :
    F.condensableClasses (electric E) = magnetic E ↔ F.Isomorphic (exchange E) := by
  rw [← of_eq_iff, ← (faithful_electric E).eq_iff]
  simp

attribute [local instance] Abelian.hasFiniteBiproducts

theorem rank : Nat.card (SimpleClass C) = 4 :=
  (Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv).symm).trans toric.rank_model

theorem nondegenerate : IsMugerNondegenerate C :=
  IsMugerNondegenerate.of_equivalence E.equiv.functor toric.nondegenerate

/-- Each representative of either proper class is Lagrangian, for every
choice of ribbon structure. Its local modules have only one simple class. -/
theorem lagrangian {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (h : CondensableAlgebraClass.of ha = electric E ∨ CondensableAlgebraClass.of ha = magnetic E) :
    fusionFPDim ℂ A = 2 ∧ IsLagrangianAlgebra ℂ A ∧
      Nat.card (SimpleClass (LocalModules A)) = 1 := by
  let := PointedFusionCategory.ofExisting ℂ C (toric.pointed_of_equivalence E)
  refine (LowRankPointed.proper_condensation (nondegenerate E) (by rw [rank E]; decide) ha ?_).2
  intro t
  have b := (CondensableAlgebraClass.bot_eq_of_iff ha).mpr t
  exact h.elim (fun u => electric_ne_bot E (b.trans u).symm)
    (fun u => magnetic_ne_bot E (b.trans u).symm)

/-- Representatives exchanged by the actual functor on monoids. -/
theorem exchanged_lagrangians :
    ∃ A B : Mon C, IsLagrangianAlgebra ℂ A.X ∧ IsLagrangianAlgebra ℂ B.X ∧
      ¬ Nonempty (A ≅ B) ∧ Nonempty ((exchange E).equiv.functor.mapMon.obj A ≅ B) ∧
      Nonempty ((exchange E).equiv.functor.mapMon.obj B ≅ A) := by
  have rep (x : CondensableAlgebraClass ℂ C) :
      ∃ A : Mon C, ∃ h : IsConnectedEtaleAlgebraObject ℂ A.X, CondensableAlgebraClass.of h = x := by
    refine Quotient.inductionOn x ?_
    exact fun A => ⟨A.obj, A.property, rfl⟩
  obtain ⟨A, ha, a⟩ := rep (electric E)
  obtain ⟨B, hb, b⟩ := rep (magnetic E)
  refine ⟨A, B, (lagrangian E ha (.inl a)).2.1, (lagrangian E hb (.inr b)).2.1, ?_, ?_, ?_⟩
  · intro h
    exact distinct E (a.symm.trans (((CondensableAlgebraClass.of_eq_of_iff ha hb).mpr h).trans b))
  · exact (CondensableAlgebraClass.of_eq_of_iff
      (ha.map (exchange E).equiv.functor (exchange E).equiv.fullyFaithfulFunctor) hb).mp
        ((congrArg (exchange E).condensableClasses a).trans ((exchange_electric E).trans b.symm))
  · exact (CondensableAlgebraClass.of_eq_of_iff
      (hb.map (exchange E).equiv.functor (exchange E).equiv.fullyFaithfulFunctor) ha).mp
        ((congrArg (exchange E).condensableClasses b).trans ((exchange_magnetic E).trans a.symm))

variable (r : RibbonStructure C)

/-- Testing an arbitrary ribbon autoequivalence is equivalent to testing
the specific lift of the electric–magnetic swap. -/
theorem ribbon_exchange_iff :
    (∃ F : LinearBraidedEquivalence ℂ C C, TensorCategory.PreservesTwist F.equiv.functor r.θ r.θ ∧
      F.condensableClasses (electric E) = magnetic E) ↔
      toric.character E r Klein.x = toric.character E r Klein.y := by
  rw [← exchange_preserves_iff]
  refine ⟨?_, fun h => ⟨exchange E, h, exchange_electric E⟩⟩
  rintro ⟨F, h, u⟩
  rw [← r.of_mem_autoSubgroup, ← of_eq_iff.mpr ((exchanges_iff E F).mp u)]
  exact (r.of_mem_autoSubgroup F).mpr h

theorem card_ribbon_of_equal (h : toric.character E r Klein.x = toric.character E r Klein.y) :
    Nat.card (r.autoSubgroup ℂ) = 2 := by
  have t := (r.of_mem_autoSubgroup _).mpr ((exchange_preserves_iff E r).mpr h)
  refine (Nat.card_eq_two_iff' 1).mpr ⟨⟨of (exchange E), t⟩, ?_, ?_⟩
  · exact fun u => exchange_ne_one E (congrArg Subtype.val u)
  · intro a ha
    exact Subtype.ext ((auto_cases E a.val).resolve_left (fun u => ha (Subtype.ext u)))

theorem card_ribbon_of_ne (h : toric.character E r Klein.x ≠ toric.character E r Klein.y) :
    Nat.card (r.autoSubgroup ℂ) = 1 := by
  have unique (a : r.autoSubgroup ℂ) : a = 1 := by
    rcases auto_cases E a.val with u | u
    · exact Subtype.ext u
    · exact (h ((exchange_preserves_iff E r).mp
        ((r.of_mem_autoSubgroup _).mp (u ▸ a.property)))).elim
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (unique a).trans (unique b).symm⟩, ⟨1⟩⟩

end CatLib.LowRankPointed.Toric
