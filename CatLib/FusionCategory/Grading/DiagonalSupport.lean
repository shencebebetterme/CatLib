/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:33 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.Grading.PrimePower
public import CatLib.FusionCategory.Grading.PointedRadical
public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.Finiteness.Pivotal
import CatLib.FusionCategory.Grading.TransparentStabilizer

/-! # Detecting trivial gradings on a numbered fusion table

If a simple fixes a summand in the sense that some left multiplication
matrix has a nonzero diagonal entry in its row, the grading of that
simple is trivial. When this holds for all simples one also gets
uniqueness of the pivot and transparency of the invertibles.
-/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Every left multiplication matrix has a nonzero diagonal entry. -/
def DiagonalSupport {n : ℕ} (t : FusionTable n) : Prop :=
  ∀ i, ∃ j, t i j j ≠ 0

namespace DiagonalSupport
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] {n : ℕ}
    {t : FusionTable n} (a : t.DiagonalSupport)
include a

section
variable [FusionCategory k C] {e : Fin n ≃ SimpleClass C} (h : categoryTable k e = t)
include h

variable [Fintype (SimpleClass C)]

theorem degree_one {G : Type*} [Group G] (d : FusionGrading k C G) (i : SimpleClass C) :
    d.degree i = 1 := by
  obtain ⟨b,rfl⟩ := e.surjective i
  obtain ⟨c,hc⟩ := a b
  have pos : 0 < categoryTable k e b c c := by rw [h]; exact Nat.pos_of_ne_zero hc
  have eq := d.mul_degree (e b) (e c) (e c) ((fusion_coeff_ne_zero_iff k _ _ _).mpr
    (Module.finrank_pos_iff_exists_ne_zero.mp pos))
  exact mul_right_cancel (eq.symm.trans (one_mul _).symm)

theorem universal_trivial : Subsingleton (fusionUniversalGradingGroup k C) := by
  have z (g : fusionUniversalGradingGroup k C) : g = 1 := by
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C g
    exact a.degree_one h _ i
  exact ⟨fun x y => (z x).trans (z y).symm⟩

theorem perfect : adjointSubcategory (⊤ : ObjectProperty C) = ⊤ := by
  rw [← fusionUniversalGrading_neutral k C]
  exact eq_top_iff.mpr fun _ _ i _ => a.degree_one h (fusionUniversalGrading k C) i

omit [Fintype (SimpleClass C)] in
theorem unique_pivot : Subsingleton (PivotalStructure C) := by
  let := SimpleClass.fintype k C
  let := a.universal_trivial h
  have one := FusionGrading.identityAut_eq_one_of_subsingleton k C
  exact ⟨fun p q => p.parameterize.symm.injective ((one _).trans (one _).symm)⟩

end

variable [BraidedFusionCategory k C] {e : Fin n ≃ SimpleClass C} (h : categoryTable k e = t)
include h
local notation "P" => invertibles k C

theorem transparent : (P) ≤ centralizerClasses k (⊤ : ObjectProperty C) := by
  let := SimpleClass.fintype k C
  have ad : (⊤ : ClosedSimpleClasses k C).adjoint = ⊤ := by
    apply eq_top_iff.mpr
    rw [← property_le_iff,property_adjoint,property_top,a.perfect h]
  have le := adjoint_le_pointed_centralizer (k := k) (C := C)
  rw [ad] at le
  have tr := (le_centralizer_iff ..).mp le
  rw [centralizer,property_top] at tr
  exact tr

theorem pointed_tannakian [CharZero k] [Fintype (SimpleClass C)] (u : SimpleClass C)
    (fixes : ∀ i : SimpleClass C, IsTensorInvertible i.rep → Nonempty (i.rep ⊗ u.rep ≅ u.rep)) :
    (P).Tannakian := by
  have tr : (P) ≤ (⊤ : ClosedSimpleClasses k C).centralizer := by
    rw [centralizer,property_top]
    exact a.transparent h
  have sym : (P) ≤ (P).centralizer := tr.trans (centralizer_antitone le_top)
  apply ((P).tannakian_iff sym).mpr
  let := (P).symmetryOfTransparent tr
  exact ((P).positive_of_stabilizer tr u (fun i hi => ⟨hi,fixes i hi⟩)).isTannakian

end DiagonalSupport
end CatLib.FusionTable
