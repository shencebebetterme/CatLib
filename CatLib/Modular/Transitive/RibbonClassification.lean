/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:10:23 +08:00
-/
module

public import CatLib.Modular.Transitive.Recognition
public import CatLib.Modular.Transitive.EvenPerron

/-! # Ribbon classification of the prime factors of a transitive modular category -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
open Tadpole ClosedSimpleClasses
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : RibbonStructure C}
local notation "N" => ribbonTwistLevel r
local notation "Sub" => ClosedSimpleClasses ℂ C
set_option backward.isDefEq.respectTransparency false

omit [Fintype (SimpleClass C)] in
theorem RibbonForm.table {D : Type*} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    {s : RibbonStructure D} {σ : ℂ ≃ₐ[ℚ] ℂ} (h : RibbonForm r s σ)
    {n : ℕ} (b : Fin n ≃ SimpleClass D) :
    ∃ a : Fin n ≃ SimpleClass C, categoryTable ℂ a = categoryTable ℂ b := by
  have t (i j l : Fin n) := conjugate_fusionMultiplicity σ.toRingEquiv
    (b i).rep (b j).rep (b l).rep
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  obtain ⟨E,_⟩ := h
  let v := SimpleClass.equivOfEquivalence E.equiv
  let a := b.trans v.symm
  have m : a.trans v = b := Equiv.ext fun i => v.apply_symm_apply (b i)
  have w : categoryTable ℂ (a.trans v) = categoryTable ℂ a :=
    categoryTable_of_equivalence E.equiv a
  rw [m] at w
  exact ⟨a,w.symm.trans (by funext i j l; exact t i j l)⟩

theorem EvenModel.action {k : ℕ} (h : EvenModel r k) (big : 3 ≤ k) (pr : (k+2).Prime) :
    Action r := by
  obtain ⟨_,w⟩ := h
  obtain ⟨a,tab⟩ := w.table (evenLabels k)
  have ind := even_independent big pr a (tab.trans (even_categoryTable k))
  exact ind.action (r.isModular_iff_isMugerNondegenerate.mpr ind.ambient)

theorem prime_iff (p : Prime (⊤ : Sub)) :
    Action r ↔ Nat.Prime N ∧ 5 ≤ N ∧ EvenModel r (N-2) := by
  refine ⟨fun h => h.ribbon_prime p,?_⟩
  rintro ⟨pr,big,m⟩
  exact m.action (by omega) (by rwa [Nat.sub_add_cancel (show 2 ≤ N by omega)])

attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels

/-- The prime factor carries the ribbon structure inherited from C. -/
def EvenFactor (r : RibbonStructure C) (A : Sub) :=
  Nat.Prime (factorLevel r A) ∧ 5 ≤ factorLevel r A ∧
    EvenModel (A.restrictRibbon r) (factorLevel r A - 2)

theorem factor_iff (A : Sub) : Modeled r A ↔ EvenFactor r A := by
  constructor
  · rintro ⟨_,⟨M⟩⟩
    exact ⟨M.prime,M.large,M.model⟩
  rintro ⟨pr,big,m⟩
  have a := m.action (by omega) (by rwa [Nat.sub_add_cancel (show 2 ≤ factorLevel r A by omega)])
  exact ⟨a.modular,a.even_data_of_prime pr⟩

/-- Ng–Wang–Zhang, Theorem 6.5 in internal product form. The equivalences
are linear, braided and compatible with every component of the ribbon twist. -/
theorem ribbon_classification (hm : r.IsModular ℂ) :
    Action r ↔ ∃ s : Set (Sub), Factorization ⊤ s ∧ Set.InjOn (factorLevel r) s ∧
      ∀ A ∈ s, EvenFactor r A := by
  simp_rw [← factor_iff]
  exact classification hm

end CatLib.Transitive
