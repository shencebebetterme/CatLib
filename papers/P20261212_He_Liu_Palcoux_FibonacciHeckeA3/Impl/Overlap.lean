/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.MoritaOverlap
public import CatLib.FusionCategory.Finiteness.MoritaClasses
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Transport
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Counting

/-! # The ranks in Theorem 1.1 from the center of the source alone

For the comparison arising from an actual module category, the overlap
of the two induction columns counts its simple objects. Transport of the
spherical data and the second indicator exclude the rank-six action.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
attribute [local instance] centerRigid fusionCategory_center
universe u

variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C)

namespace HeckeCenter

theorem regular (H : HeckeRules C) (h : HeckeCenter C) : h.m = candidate 0 0 :=
  h.fixed.dualRank_twentyFour_iff.mp
    (h.rank.symm.trans ((Nat.card_congr H.e.symm).trans (Nat.card_fin _)))

section Witness
variable {D M : Type*} [Category* D] [FusionCategory ℂ D]
    [Category.{0} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    (t : MoritaDualEquivalence (C := C) (D := D) ℂ M)
    (ex : IsExactModuleAction C M)

/-- The labeling of the dual induced by the actual center comparison. -/
def along : HeckeCenter D :=
  (h.exists_transport (t.braidedCenterEquivalence ex)).choose

theorem along_e (i : Fin 29) :
    (h.along t ex).e i = SimpleClass.mapEquivalence
      (t.braidedCenterEquivalence ex).equiv.functor (h.e i) :=
  (h.exists_transport (t.braidedCenterEquivalence ex)).choose_spec i

include H in
theorem along_rank : heckeRank (h.along t ex).m = Nat.card (SimpleClass M) := by
  let := Fintype.ofEquiv (Fin 29) h.e
  rw [heckeRank, ← h.regular H, overlap, ← t.overlap ex, ← h.e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold m
  rw [h.along_e]

end Witness

variable (M : SemisimpleModuleModel.{u} ℂ C)

abbrev exactAction : IsExactModuleAction C M.carrier :=
  fun _ _ _ => projective_of_semisimple M.semisimple _

abbrev partner : HeckeCenter M.partner.carrier :=
  h.along M.comparison (exactAction M)

include H in
theorem heckeRank_partner : heckeRank (h.partner M).m = Nat.card (SimpleClass M.carrier) :=
  h.along_rank H M.comparison (exactAction M)

local instance (X : C) : Limits.PreservesFiniteColimits (actionLeft M.carrier X) :=
  (actionLeft_exact X).2

theorem partner_m (b : Fin 29) :
    (h.partner M).m b =
      Module.finrank ℂ (𝟙_ (DualModuleCategory C M.carrier ℂ) ⟶
        DualModuleCategory.centralActionObj (M := M.carrier) ℂ (h.e b).rep) := by
  unfold partner m
  rw [h.along_e]
  exact M.comparison.vacuum_map (exactAction M) (h.e b)

include H h in
theorem rank_ne_six : Nat.card (SimpleClass M.carrier) ≠ 6 := by
  rw [← h.heckeRank_partner H M]
  exact (h.partner M).heckeRank_ne_six

include h in
theorem no_six (H : HeckeRules C) : IsEmpty (H.Fiber .r6) := by
  constructor
  rintro ⟨x,hx⟩
  have eq := H.actionRow_rank x
  rw [hx] at eq
  clear hx
  induction x using Quotient.inductionOn with
  | _ M => exact h.rank_ne_six H M eq.symm

include h in
theorem no_algebra_six (H : HeckeRules C) :
    ¬ GoldenRatio.HasAlgebra H.e Actions.Model.r6.profile := by
  rw [← H.fiber_algebra_iff]
  exact fun ⟨x⟩ => (h.no_six H).false x

include H h in
/-- In every genuine Morita witness the two ranks occur together
in exactly one row of Table 1. -/
theorem ranks {D M : Type*} [Category* D] [FusionCategory ℂ D]
    [Category.{0} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    (t : MoritaDualEquivalence (C := C) (D := D) ℂ M)
    (ex : IsExactModuleAction C M) :
    ∃! r : Row, r.moduleRank = Nat.card (SimpleClass M) ∧ r.rank = Nat.card (SimpleClass D) := by
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := t.finiteAbelian ex
  let : Projective (𝟙_ C) := FusionCategory.projective ℂ _
  let ss := ex.semisimple ℂ
  let := t.nonempty_simples ss
  let s := h.along t ex
  have eigh : heckeRank s.m ≠ 18 := by
    rw [show heckeRank s.m = _ from h.along_rank H t ex]
    exact module_rank_ne_eighteen H.e H.unit H.fusion H.sd ss (t.indecomposable ss)
  rw [← h.along_rank H t ex, s.rank]
  apply s.fixed.unique_row
  have six := s.heckeRank_ne_six
  obtain ⟨i,hi⟩ := isFixed_iff.mp s.fixed
  rw [hi, (rank_table i).1] at six eigh
  rw [hi, (rank_table i).2.1]
  fin_cases i <;> first | contradiction | decide

end HeckeCenter
end CatLib.MoritaClassification
