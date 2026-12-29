/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:53:33 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.RepresentationRows
public import CatLib.Models.FiniteGroupRepresentations.BraidedRestriction
public import CatLib.Models.FiniteGroupRepresentations.UniversalGrading
public import CatLib.FusionCategory.Symmetric.DeligneConsequences

/-! # Recovering a centerless group from a symmetric rank-five row

Diagonal support eliminates the parity in symmetric reconstruction.
The same grading calculation identifies the center of the reconstructed
group and leaves the concrete finite group recognition problem.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FiniteGroupRepresentations FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

theorem FusionTable.DiagonalSupport.tannakian {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C] {n : ℕ}
    {t : FusionTable n} (a : t.DiagonalSupport) {e : Fin n ≃ SimpleClass C}
    (h : categoryTable k e = t) : IsTannakian k C := by
  let := Fintype.ofEquiv (Fin n) e
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k C
  apply IsPositiveSymmetricOver.isTannakian
  intro i
  exact p.dimension_neutral k hp (((p.grading k).component_simple_rep 1 i).mpr
    (a.degree_one h (p.grading k) i))

namespace RankFive.IntegralRule

variable (r : IntegralRule) {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = r.table)

include h in
theorem symmetric_reconstruction (a : r.table.DiagonalSupport)
    (sym : ∀ X Y : C, Centralizes X Y) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = r.order ∧
      Subsingleton (Subgroup.center G) ∧ Nat.card (ConjClasses G) = 5 ∧
      Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ G)) := by
  let : SymmetricCategory C := { toBraidedCategory := inferInstance, symmetry := sym }
  obtain ⟨G,g,fin,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep ℂ C).mp (a.tannakian h)
  refine ⟨G,g,fin,?_,?_,?_,⟨E⟩⟩
  · have size := (FiniteGroupRepresentations.globalFPDim ℂ G).symm.trans
      ((fusionGlobalFPDim_equivalence ℂ E.equiv).symm.trans (r.total h))
    exact_mod_cast size
  · let := Fintype.ofEquiv (Fin 5) e
    let := a.universal_trivial h
    obtain ⟨f⟩ := universal_of_equivalence ℂ G E.equiv
    exact f.symm.injective.subsingleton
  · rw [← rank_eq_classNumber G,← Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv),
      ← Nat.card_congr e,Nat.card_fin]

/-- The constant family of ordinary symmetric models. -/
def symmetricModel : Unit → RibbonRealization.{1,0} ℂ r.laws := fun _ => r.ribbon

/-- Recognition of a centerless group from its order and class number. -/
def Recognized : Prop := ∀ (G : Type) [Group G] [Finite G], Nat.card G = r.order →
  Subsingleton (Subgroup.center G) → Nat.card (ConjClasses G) = 5 →
  Nonempty (r.group ≃* G)

include h in
theorem ordinary (a : r.table.DiagonalSupport) (sym : ∀ X Y : C, Centralizes X Y)
    (group : r.Recognized) :
    Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ r.group)) := by
  obtain ⟨G,g,fin,d,z,c,⟨E⟩⟩ := r.symmetric_reconstruction h a sym
  obtain ⟨f⟩ := group G d z c
  exact ⟨E.trans (braidedRestriction ℂ f)⟩

/-- A criterion for all braided realizations of one of these rules to
be the ordinary representation category of the indicated group. -/
theorem symmetric_models (a : r.table.DiagonalSupport)
    (sym : ∀ P : BraidedRealization.{1,0} ℂ r.laws, ∀ X Y : P.C, Centralizes X Y)
    (group : r.Recognized) :
    BraidedModels r.symmetricModel :=
  ⟨fun P => ⟨(), r.ordinary P.table_eq a (sym P) group⟩,
    fun _ _ _ => Subsingleton.elim _ _⟩

end RankFive.IntegralRule
end CatLib
