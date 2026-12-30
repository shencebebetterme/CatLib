/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:51:30 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciTimesC2
public import CatLib.Classification.RankTwo.FibonacciRepresentatives
public import CatLib.Classification.Pointed.Choices
import CatLib.FusionCategory.Grothendieck.ModularFiber

/-! # Representatives and forgetful maps for Fibonacci times C₂

The two flags of the Fibonacci factor record the Yang–Lee conjugation
and reversal of braiding. The pointed factor records its cocycle, its
premetric form, or its form and sign. Computing the actual forgetful maps
in these coordinates also determines the choices up to autoequivalence
on each fixed tensor or braided realization.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FibonacciTimesC2
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

local notation "H" => Model.fibonacciTimesC2.table_laws
local notation "L" => RankTwo.table_laws 1
local notation "R" => RankTwo.table_laws 0
local notation "S" => LowRankPointed.Shape.cyclicTwo

abbrev TensorClass := Quotient (Realization.tensorSetoid.{1,0,0} ℂ H)
abbrev BraidedClass := Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ H)
abbrev RibbonClass := Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ H)
abbrev NondegenerateClass := Quotient (BraidedRealization.nondegenerateSetoid.{1,0} H)
abbrev ModularClass := Quotient (RibbonRealization.modularSetoid.{1,0} H)

theorem tensorClasses_mk (M : TensorModel) :
    tensorClasses (Quotient.mk _ M) =
      (Quotient.mk _ (tensorFactor M 1),Quotient.mk _ (tensorFactor M 0)) := by
  apply tensorClasses.symm.injective
  rw [Equiv.symm_apply_apply]
  exact (Quotient.sound (tensor_cover M)).symm

theorem braidedClasses_mk (M : BraidedModel) :
    braidedClasses (Quotient.mk _ M) =
      (Quotient.mk _ (braidedFactor M 1),Quotient.mk _ (braidedFactor M 0)) := by
  apply braidedClasses.symm.injective
  rw [Equiv.symm_apply_apply]
  exact (Quotient.sound (braided_cover M)).symm

theorem ribbonClasses_mk (M : RibbonModel) :
    ribbonClasses (Quotient.mk _ M) =
      (Quotient.mk _ (ribbonFactor M 1),Quotient.mk _ (ribbonFactor M 0)) := by
  apply ribbonClasses.symm.injective
  rw [Equiv.symm_apply_apply]
  exact (Quotient.sound (ribbon_cover M)).symm

def tensorParameters : TensorClass ≃ Bool × Fin 2 :=
  tensorClasses.trans (Equiv.prodCongr Fibonacci.tensorRepresentatives.symm (S).tensorClasses)

def braidedParameters : BraidedClass ≃ (Bool × Bool) × Fin 4 :=
  braidedClasses.trans (Equiv.prodCongr Fibonacci.braidedRepresentatives.symm (S).braidedClasses)

def ribbonParameters : RibbonClass ≃ (Bool × Bool) × (S).Signed :=
  ribbonClasses.trans (Equiv.prodCongr Fibonacci.ribbonRepresentatives.symm (S).ribbonClasses)

def nondegenerateParameters : NondegenerateClass ≃
    (Bool × Bool) × {i : Fin 4 // i.val < 2} :=
  nondegenerateClasses.trans (Equiv.prodCongr Fibonacci.braidedRepresentatives.symm
    (S).nondegenerate_classified.classesEquiv)

def modularParameters : ModularClass ≃
    (Bool × Bool) × {a : (S).Signed // a.1.val < 2} :=
  modularClasses.trans (Equiv.prodCongr Fibonacci.ribbonRepresentatives.symm
    (S).modular_classified.classesEquiv)

private theorem forget_orientation (q : Quotient Fibonacci.braidedRel) :
    Fibonacci.tensorRepresentatives.symm (BraidedRealization.forgetBraiding ℂ L q) =
      (Fibonacci.braidedRepresentatives.symm q).1 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := Fibonacci.braidedRepresentatives.surjective q
  rw [Equiv.symm_apply_apply]
  apply Fibonacci.tensorRepresentatives.symm_apply_eq.mpr
  cases j <;> rfl

private theorem forget_fibonacci_ribbon (q : Quotient Fibonacci.ribbonRel) :
    Fibonacci.braidedRepresentatives.symm (RibbonRealization.forgetRibbon ℂ L q) =
      Fibonacci.ribbonRepresentatives.symm q := by
  obtain ⟨i,rfl⟩ := Fibonacci.ribbonRepresentatives.surjective q
  rw [Equiv.symm_apply_apply,Fibonacci.ribbonRepresentatives_apply]
  exact Fibonacci.braidedRepresentatives.symm_apply_eq.mpr rfl

/-- The orientation is forgotten and the pointed class retains only
the cyclic associator. -/
def tensorIndex (x : (Bool × Bool) × Fin 4) : Bool × Fin 2 :=
  (x.1.1,(S).forgetIndex x.2)

def braidedIndex (x : (Bool × Bool) × (S).Signed) : (Bool × Bool) × Fin 4 :=
  (x.1,x.2.1)

/-- Compute the forgetful map on actual linear equivalence classes. -/
theorem forget_braiding (q : BraidedClass) :
    tensorParameters (BraidedRealization.forgetBraiding ℂ H q) =
      tensorIndex (braidedParameters q) := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep q
  rw [tensorParameters,braidedParameters,Equiv.trans_apply,Equiv.trans_apply,
    BraidedRealization.forgetBraiding_mk,tensorClasses_mk,braidedClasses_mk]
  exact Prod.ext (forget_orientation (Quotient.mk _ (braidedFactor M 1)))
    ((S).tensorClasses_forget (Quotient.mk _ (braidedFactor M 0)))

/-- The pointed sign is exactly the extra ribbon parameter. -/
theorem forget_ribbon (q : RibbonClass) :
    braidedParameters (RibbonRealization.forgetRibbon ℂ H q) =
      braidedIndex (ribbonParameters q) := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep q
  rw [ribbonParameters,braidedParameters,Equiv.trans_apply,Equiv.trans_apply,
    RibbonRealization.forgetRibbon_mk,ribbonClasses_mk,braidedClasses_mk]
  exact Prod.ext (forget_fibonacci_ribbon (Quotient.mk _ (ribbonFactor M 1)))
    ((S).braidedClasses_forget (Quotient.mk _ (ribbonFactor M 0)))

theorem nondegenerateClasses_mk (M : BraidedRealization.Nondegenerate.{1,0} H) :
    nondegenerateClasses (Quotient.mk _ M) =
      (Quotient.mk _ (braidedFactor M.val 1),
       Quotient.mk _ ⟨braidedFactor M.val 0,(nondegenerate_iff M.val).mp M.property⟩) := by
  apply nondegenerateClasses.symm.injective
  rw [Equiv.symm_apply_apply]
  symm
  apply Quotient.sound
  exact braided_cover M.val

theorem modularClasses_mk (M : RibbonRealization.Modular.{1,0} H) :
    modularClasses (Quotient.mk _ M) =
      (Quotient.mk _ (ribbonFactor M.val 1),
       Quotient.mk _ ⟨ribbonFactor M.val 0,(modular_iff M.val).mp M.property⟩) := by
  apply modularClasses.symm.injective
  rw [Equiv.symm_apply_apply]
  symm
  apply Quotient.sound
  exact ribbon_cover M.val

def nondegenerateIndex (x : (Bool × Bool) × {a : (S).Signed // a.1.val < 2}) :
    (Bool × Bool) × {i : Fin 4 // i.val < 2} :=
  (x.1,⟨x.2.val.1,x.2.property⟩)

theorem forget_modular (q : ModularClass) :
    nondegenerateParameters (RibbonRealization.forgetModularRibbon H q) =
      nondegenerateIndex (modularParameters q) := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep q
  let := BraidedFusionCategory.ofExisting ℂ M.val.C
  let b : BraidedRealization.Nondegenerate.{1,0} H := ⟨M.val.toBraidedRealization,
    M.val.ribbon.isMugerNondegenerate_of_isModular ℂ M.property⟩
  change nondegenerateParameters (Quotient.mk _ b) = _
  rw [nondegenerateParameters,modularParameters,Equiv.trans_apply,Equiv.trans_apply,
    nondegenerateClasses_mk,modularClasses_mk]
  exact Prod.ext (forget_fibonacci_ribbon (Quotient.mk _ (ribbonFactor M.val 1)))
    (Subtype.ext ((S).forget_ribbon (ribbonFactor M.val 0)))

private theorem fiber_card {X Y I J : Type*} (e : X ≃ I) (d : Y ≃ J)
    (f : X → Y) (g : I → J) (h : ∀ x, d (f x) = g (e x))
    (n : ℕ) [Fintype I] [DecidableEq J]
    (size : ∀ j : J, Fintype.card {i // g i = j} = n) (y : Y) :
    Nat.card {x // f x = y} = n := by
  rw [Nat.card_congr (e.subtypeEquiv (q := fun i => g i = d y)
    (fun x => by rw [← h,d.injective.eq_iff])),Nat.card_eq_fintype_card,size]

/-- On any given tensor realization, four braidings up to autoequivalence. -/
theorem card_braidings (M : TensorModel) : Nat.card (Quotient M.braidingSetoid) = 4 :=
  (Nat.card_congr M.braidingClasses).trans
    (fiber_card braidedParameters tensorParameters _ _ forget_braiding 4 (by decide +kernel) _)

/-- On the same tensor category, eight choices of a braiding and a ribbon. -/
theorem card_ribbon_choices (M : TensorModel) : Nat.card (Quotient M.ribbonChoiceSetoid) = 8 := by
  rw [Nat.card_congr M.ribbonChoiceClasses]
  refine fiber_card ribbonParameters tensorParameters
    (fun x => BraidedRealization.forgetBraiding ℂ H (RibbonRealization.forgetRibbon ℂ H x))
    (tensorIndex ∘ braidedIndex) (fun x => ?_) 8 (by decide +kernel) _
  rw [forget_braiding,forget_ribbon]
  rfl

/-- Every fixed braided realization has exactly two inequivalent ribbons. -/
theorem card_ribbons (M : BraidedModel) : Nat.card (Quotient M.ribbonChoiceSetoid) = 2 :=
  (Nat.card_congr M.ribbonChoiceClasses).trans
    (fiber_card ribbonParameters braidedParameters _ _ forget_ribbon 2 (by decide +kernel) _)

/-- Both signs above a nondegenerate braiding give modular ribbons. -/
theorem card_modular_fiber (q : NondegenerateClass) :
    Nat.card {r : ModularClass // RibbonRealization.forgetModularRibbon H r = q} = 2 := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep q
  exact (Nat.card_congr (P.val.ribbonClassesOverNondegenerate P.property)).symm.trans
    (card_ribbons P.val)

/-- The pointed associator completely decides whether the braiding is
nondegenerate. In particular this property is constant on each tensor class. -/
theorem nondegenerate_tensor_iff (M : BraidedModel) :
    IsMugerNondegenerate M.C ↔ (tensorParameters (Quotient.mk _ M.toRealization)).2 = 1 := by
  let Q := braidedFactor M 0
  let := PointedFusionCategory.ofExisting ℂ Q.C ((S).pointed Q.toRealization)
  change IsMugerNondegenerate M.C ↔
    (tensorParameters (BraidedRealization.forgetBraiding ℂ H (Quotient.mk _ M))).2 = 1
  rw [forget_braiding,nondegenerate_iff,braidedParameters,Equiv.trans_apply,braidedClasses_mk]
  exact ((S).preNondegenerate_iff Q.C ((S).braided_realization Q).choose_spec.1).trans
    ((by decide : ∀ i : Fin 4, i.val < 2 ↔ (S).forgetIndex i = 1) _)

theorem modular_tensor_iff (M : RibbonModel) :
    M.ribbon.IsModular ℂ ↔ (tensorParameters (Quotient.mk _ M.toRealization)).2 = 1 := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact M.ribbon.isModular_iff_isMugerNondegenerate.trans
    (nondegenerate_tensor_iff M.toBraidedRealization)

/-- A modular structure exists on a fixed tensor realization precisely for
the nontrivial pointed associator, independently of the Fibonacci form. -/
theorem admits_modular_iff (M : TensorModel) :
    (∃ c : RibbonChoices M.C, (M.withRibbon c).ribbon.IsModular ℂ) ↔
      (tensorParameters (Quotient.mk _ M)).2 = 1 := by
  refine ⟨fun ⟨c,h⟩ => (modular_tensor_iff (M.withRibbon c)).mp h,fun h => ?_⟩
  have p : 0 < Nat.card (Quotient M.ribbonChoiceSetoid) := by rw [card_ribbon_choices]; decide
  obtain ⟨c⟩ := (Nat.card_pos_iff.mp p).1
  exact ⟨c.out,(modular_tensor_iff (M.withRibbon c.out)).mpr h⟩

end CatLib.RankFour.FibonacciTimesC2
