/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:22:44 +08:00
-/
module

public import CatLib.Classification.Modular.Etale
public import CatLib.Classification.Modular.WittClasses
public import CatLib.FusionCategory.Witt.MinimalCondensation

/-! # Direct Witt reduction of complex modular categories of rank at most five

A nontrivial algebra is already maximal. If none exists use the vacuum.
The local category on this single step is a minimal representative. At
rank four every proper step gives the trivial class, and at rank five it
gives one of the two oriented pointed models of rank three.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure.IsModular
open CategoryTheory MonoidalCategory CondensableAlgebraClass LowRankPointed
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5)
    {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)

include ha in
private theorem two_le_of_proper (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    2 ≤ Nat.card (SimpleClass C) := by
  let := SimpleClass.fintype ℂ C
  have nt : Nontrivial (SimpleClass C) := by
    by_contra! sub
    exact ne (ha.trivial_of_only_unit (fun _ _ => sub.elim _ _))
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr nt

include m hi

/-- Any proper algebra suffices. The vacuum suffices only for an already
anisotropic input. -/
theorem isMax_iff :
    IsMax (of ha) ↔ IsCompletelyAnisotropic ℂ C ∨ ¬ Nonempty (Mon.trivial C ≅ Mon.mk A) := by
  constructor
  · intro max
    by_cases vac : Nonempty (Mon.trivial C ≅ Mon.mk A)
    · left
      intro B b hb
      have z := (bot_eq_of_iff ha).mpr vac
      rw [← z] at max
      exact (bot_eq_of_iff hb).mp (le_bot_iff.mp (max (bot_le : ⊥ ≤ of hb))).symm
    exact .inr vac
  · rintro (anis|ne)
    · exact fun _ _ => (completelyAnisotropic_iff_subsingleton.mp anis).elim _ _ |>.le
    exact (LocalModules.anisotropic_iff_maximal ℂ A ha).mp
      (m.local_anisotropic_of_proper (two_le_of_proper ha ne) hi ha ne)

variable {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    {s : RibbonStructure D} (n : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) ≤ 5)
    {B : D} [MonObj B] (hb : IsConnectedEtaleAlgebraObject ℂ B)
    (a : IsCompletelyAnisotropic ℂ C ∨ ¬ Nonempty (Mon.trivial C ≅ Mon.mk A))
    (b : IsCompletelyAnisotropic ℂ D ∨ ¬ Nonempty (Mon.trivial D ≅ Mon.mk B))

include n hd a b in
/-- Compare the classes of two specified categories using the actual
local module categories over any two eligible algebras. -/
theorem wittClass_eq_iff_local :
    m.wittClass = n.wittClass ↔
      letI := ha.1.1
      letI := hb.1.1
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (LocalModules B)) := by
  let := ha.1.1
  let := hb.1.1
  exact m.nondegenerateModel.wittClass_eq_iff_local n.nondegenerateModel ha hb
    ((m.isMax_iff hi ha).mpr a) ((n.isMax_iff hd hb).mpr b)

include n hd a b in
/-- A comparison with the reversed braiding instead detects inverse classes. -/
theorem wittClass_eq_neg_iff_local :
    m.wittClass = -n.wittClass ↔
      letI := ha.1.1
      letI := hb.1.1
      letI := reverseBraiding (LocalModules B)
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (LocalModules B)) := by
  let := ha.1.1
  let := hb.1.1
  exact m.nondegenerateModel.wittClass_eq_neg_iff_local n.nondegenerateModel ha hb
    ((m.isMax_iff hi ha).mpr a) ((n.isMax_iff hd hb).mpr b)

/-- One step with a specified algebra produces the minimal representative.
In rank five the label in the conclusion records the orientation. -/
theorem direct_reduction (max : IsMax (of ha)) :
    letI := ha.1.1
    letI := LocalModules.braidedFusion ℂ A ha
    letI := (LocalModules.braidedFusion ℂ A ha).rigid
    IsCompletelyAnisotropic ℂ (LocalModules A) ∧
      (∀ Y : Witt.Model ℂ, m.wittClass = Witt.classOf Y →
        fusionGlobalFPDim (C := LocalModules A) ℂ ≤ fusionGlobalFPDim (C := Y.C) ℂ) ∧
      ((IsCompletelyAnisotropic ℂ C ∧ Nonempty (LinearBraidedEquivalence ℂ C (LocalModules A))) ∨
        (Nat.card (SimpleClass C) = 4 ∧ IsLagrangianAlgebra ℂ A ∧
          TensorCategory.IsBraidedEquivalent ℂ (LocalModules A) (FGModuleCat.{0} ℂ)) ∨
        (Nat.card (SimpleClass C) = 5 ∧ Nat.card (SimpleClass (LocalModules A)) = 3 ∧
          ∃! x : Label, Nonempty (LinearBraidedEquivalence ℂ x.Model (LocalModules A)))) := by
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  let X := m.nondegenerateModel
  have t := X.localModel_anisotropic ha max
  refine ⟨t,fun Y eq => X.localModel_minimal Y ha max (eq.trans
    (NondegenerateBraidedFusion.wittClass_model Y).symm),?_⟩
  rcases (m.isMax_iff hi ha).mp max with an | ne
  · exact .inl ⟨an,(X.wittClass_eq_iff_braided (X.localModel ha) an t).mp
      (X.wittClass_localModel ha).symm⟩
  right
  rcases m.proper_condensation (two_le_of_proper ha ne) hi ha ne with
    ⟨four,_,lag,E⟩|⟨five,_,_,three,p⟩
  · exact .inl ⟨four,lag,E⟩
  exact .inr ⟨five,three,p⟩

/-- Exactly the vacuum and the rank-four models with a proper connected
étale algebra have zero Witt class. -/
theorem wittClass_eq_zero_iff :
    m.wittClass = 0 ↔ Nat.card (SimpleClass C) = 1 ∨
      (Nat.card (SimpleClass C) = 4 ∧ ¬ IsCompletelyAnisotropic ℂ C) := by
  let X := m.nondegenerateModel
  by_cases an : IsCompletelyAnisotropic ℂ C
  · exact (X.wittClass_eq_zero_iff_rank_one an).trans (by simp [an])
  unfold IsCompletelyAnisotropic at an
  push Not at an
  obtain ⟨U,u,h,empty⟩ := an
  have ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk U) := fun ⟨e⟩ => empty.false e
  have lo := two_le_of_proper h ne
  have t := X.localModel_anisotropic h ((m.isMax_iff hi h).mpr (.inr ne))
  change X.wittClass = 0 ↔ _
  rw [← X.wittClass_localModel h,(X.localModel h).wittClass_eq_zero_iff_rank_one t]
  change Nat.card (SimpleClass (LocalModules U)) = 1 ↔ _
  have not_an : ¬ IsCompletelyAnisotropic ℂ C := fun a => ne (a U h)
  rcases m.proper_condensation lo hi h ne with ⟨four,_,lag,_⟩|⟨five,_,_,three,_⟩
  · exact iff_of_true ((isLagrangianAlgebra_iff_local_rank_one ℂ U h X.nd).mp lag)
      (.inr ⟨four,not_an⟩)
  omega

end CatLib.RibbonStructure.IsModular
