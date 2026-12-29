/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:19:52 +08:00
-/
module

public import CatLib.Classification.Modular.StandardClasses
public import CatLib.FusionCategory.Witt.CondensationCriterion
public import CatLib.FusionCategory.Pointed.RankOne

/-! # Witt classes of modular models of fixed rank

The class of an actual category does not require a numbering or fixed
universes. On the quotient by braided equivalence, completely anisotropic
models yield distinct Witt classes, even when comparing different ranks.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace RibbonStructure.IsModular
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ)

/-- Forget the choice of ribbon but retain nondegeneracy. -/
abbrev nondegenerateModel : NondegenerateBraidedFusion ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact ⟨C,r.isMugerNondegenerate_of_isModular ℂ m⟩

/-- The oriented Witt class, independent of the choice of ribbon. -/
def wittClass : WittGroup ℂ := m.nondegenerateModel.wittClass

variable {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    {s : RibbonStructure D} (n : s.IsModular ℂ)

theorem wittClass_congr (E : LinearBraidedEquivalence ℂ C D) :
    m.wittClass = n.wittClass :=
  m.nondegenerateModel.wittClass_congr (Y := n.nondegenerateModel) E

theorem wittClass_eq_iff_braided (a : IsCompletelyAnisotropic ℂ C)
    (b : IsCompletelyAnisotropic ℂ D) :
    m.wittClass = n.wittClass ↔ Nonempty (LinearBraidedEquivalence ℂ C D) :=
  m.nondegenerateModel.wittClass_eq_iff_braided n.nondegenerateModel a b

theorem wittClass_eq_zero_of_rank_one (one : Nat.card (SimpleClass C) = 1) :
    m.wittClass = 0 := by
  obtain ⟨M,⟨E⟩⟩ := m.nondegenerateModel.exists_wittModel
  apply (m.nondegenerateModel.wittClass_eq (M := M) E).trans
  apply Witt.zero_of_units
  rw [← fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits, fusionGlobalFPDim_eq_one_iff_rank_one]
  exact (Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).trans one

end RibbonStructure.IsModular

namespace ModularRankModel
variable {n l : ℕ}

theorem rank_eq (P : ModularRankModel n) : Nat.card (SimpleClass P.carrier) = n :=
  (Nat.card_congr P.numbering.symm).trans (Nat.card_fin _)

abbrev wittClass (P : ModularRankModel n) : WittGroup ℂ :=
  RibbonStructure.IsModular.wittClass (r := P.twist) P.modular.modular

namespace BraidedClasses

def witt : BraidedClasses n → WittGroup ℂ :=
  Quotient.lift wittClass (fun X Y ⟨E⟩ =>
    RibbonStructure.IsModular.wittClass_congr (r := X.twist) X.modular.modular
      (s := Y.twist) Y.modular.modular E)

def anisotropic : BraidedClasses n → Prop :=
  Quotient.lift (fun P => IsCompletelyAnisotropic ℂ P.carrier)
    (fun _ _ ⟨E⟩ => propext E.completelyAnisotropic_iff)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = n)

@[simp] theorem witt_braidedClassOf : witt (braidedClassOf m h) = m.wittClass := by
  let P := (exists_standard m h).choose
  exact RibbonStructure.IsModular.wittClass_congr (r := P.twist) P.modular.modular m
    (exists_standard m h).choose_spec.choose

@[simp] theorem anisotropic_braidedClassOf :
    anisotropic (braidedClassOf m h) ↔ IsCompletelyAnisotropic ℂ C :=
  (exists_standard m h).choose_spec.choose.completelyAnisotropic_iff

/-- Minimal representatives in the same Witt class necessarily have the same rank. -/
theorem rank_eq_of_witt {u : BraidedClasses n} {v : BraidedClasses l}
    (a : anisotropic u) (b : anisotropic v) (e : witt u = witt v) : n = l := by
  revert a b e
  refine Quotient.inductionOn₂ u v ?_
  intro X Y a b e
  obtain ⟨E⟩ := (RibbonStructure.IsModular.wittClass_eq_iff_braided (r := X.twist)
    X.modular.modular (s := Y.twist) Y.modular.modular a b).mp e
  exact X.rank_eq.symm.trans ((Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).trans Y.rank_eq)

theorem witt_injective : Function.Injective (fun u : {x : BraidedClasses n // anisotropic x} => witt u.val) := by
  rintro ⟨u,a⟩ ⟨v,b⟩
  refine fun e => Subtype.ext ?_
  revert a b e
  refine Quotient.inductionOn₂ u v ?_
  intro X Y a b e
  exact Quotient.sound ((RibbonStructure.IsModular.wittClass_eq_iff_braided (r := X.twist)
    X.modular.modular (s := Y.twist) Y.modular.modular a b).mp e)

end BraidedClasses
end ModularRankModel
namespace LowRankModular
open ModularRankModel TensorCategory

/-- Braided classes admitting a connected étale algebra other than the vacuum. -/
abbrev Nonminimal (n : ℕ) := {q : BraidedClasses.{1} n // ¬ q.anisotropic}

section Models
variable {n : ℕ} {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [BraidedCategory C] [BraidedCategory D]
    {r : RibbonStructure C} {s : RibbonStructure D} (m : r.IsModular ℂ)
    (h : Nat.card (SimpleClass C) = n) (a : ¬ IsCompletelyAnisotropic ℂ C)
    (u : s.IsModular ℂ) (g : Nat.card (SimpleClass D) = n) (b : ¬ IsCompletelyAnisotropic ℂ D)

def nonminimalClass : Nonminimal n :=
  ⟨braidedClassOf m h,mt (BraidedClasses.anisotropic_braidedClassOf m h).mp a⟩

theorem nonminimalClass_eq_iff :
    nonminimalClass m h a = nonminimalClass u g b ↔ IsBraidedEquivalent ℂ C D :=
  Subtype.ext_iff.trans (braidedClassOf_eq_iff m h u g)

theorem braidedClassOf_eq_model (P : ModularRankModel.{1} n) :
    braidedClassOf m h = Quotient.mk _ P ↔ IsBraidedEquivalent ℂ C P.carrier := by
  rw [← braidedClassOf_model P,braidedClassOf_eq_iff]

end Models

end LowRankModular
end CatLib
