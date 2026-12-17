/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Initial
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Generators
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Blocks
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence

/-! # Recognizing the dual of a rank-two exceptional module

For a given exceptional category, the comparison and the rank of the
module determine whether the dual has the Hecke fusion rules. In
particular the rank-two construction produces a positive realization of
the marked table before any use of uniqueness of positive realizations.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction
open HeckeRules SemisimpleModuleModel
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

def NoncommutativeSeven (C : Type*) [Category* C] [FusionCategory ℂ C] : Prop :=
  Nat.card (SimpleClass C) = 7 ∧ ∃ a b : GrothendieckRing C, a * b ≠ b * a

namespace HeckeCenter
variable {P C : Type} [Category.{0} P] [Category.{0} C] [FusionCategory ℂ P] [FusionCategory ℂ C]
    (p : HeckeCenter P) (seven : NoncommutativeSeven P)

theorem exceptional_iff : NoncommutativeSeven P ↔ p.m = candidate 2 1 :=
  p.rank_two_iff_noncommutative_seven.symm.trans p.fixed.heckeRank_two_iff

include p seven

theorem theorem3_1_rules (M : SemisimpleModuleModel.{0} ℂ P)
    (t : MoritaDualEquivalence (C := P) (D := C) ℂ M.carrier) :
    Nonempty (HeckeRules C) ↔ Nat.card (SimpleClass M.carrier) = 2 := by
  let k := p.along t (exactAction M)
  rw [← p.exceptional_along t (exactAction M) (p.exceptional_iff.mp seven),
    k.fixed.exceptionalRank_two_iff, k.fixed.dualRank_twentyFour_iff]
  exact ⟨fun ⟨K⟩ => k.regular K, k.hecke_rules⟩

/-- A rank-two action supplied by the algebra calculation produces an
actual positive Hecke category with a Morita comparison. -/
theorem hecke_partner (two : GoldenRatio.HasRankTwoModule P) :
    ∃ M : SemisimpleModuleModel.{0} ℂ P, Nat.card (SimpleClass M.carrier) = 2 ∧
      Nonempty (HeckeRules M.partner.carrier) ∧ IsPseudoUnitary M.partner.carrier := by
  obtain ⟨N,cat,ab,lin,fin,act,lm,ss,ir,card⟩ := two
  have nz : Nonempty (SimpleClass N) := (Nat.card_pos_iff.mp (card.symm ▸ Nat.zero_lt_two)).1
  let M : SemisimpleModuleModel.{0} ℂ P := ⟨N,ss,nz,ir⟩
  exact ⟨M,card,(p.theorem3_1_rules seven M M.comparison).mpr card,(p.partner M).pseudoUnitary⟩

theorem positive_hecke_of_cells
    (cells : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 8 + 12*φ →
      Nonempty (AlgebraX6.Cells i.rep)) :
    ∃ D : FusionModel.{0,0,0} ℂ, Nonempty (HeckeRules D.carrier) ∧ IsPseudoUnitary D.carrier ∧
      AreCategoricallyMoritaEquivalent.{0,0} ℂ P D.carrier ∧ HaveEquivalentCenters ℂ P D.carrier := by
  obtain ⟨M,_,k,pu⟩ := p.hecke_partner seven
    (p.exceptional_two (p.exceptional_iff.mp seven) cells)
  exact ⟨M.partner,k,pu,M.partner_morita,M.partner_morita.equivalentCenters⟩

omit seven in
/-- The comparison in the reverse direction automatically has rank two
over the marked source. -/
theorem comparison_at_two (H : HeckeRules C) (b : AreCategoricallyMoritaEquivalent.{0,0} ℂ P C)
    (seven : NoncommutativeSeven P) :
    ∃ (h : HeckeCenter C) (M : SemisimpleModuleModel.{0} ℂ C),
      h.m = candidate 0 0 ∧ H.Lifts M .r2 ∧
      Nonempty (MoritaDualEquivalence (C := C) (D := P) ℂ M.carrier) := by
  obtain ⟨E⟩ := b.equivalentCenters.nonempty_linearBraidedEquivalence
  obtain ⟨h,_⟩ := p.exists_transport E
  obtain ⟨N,cat,ab,lin,act,lm,ex,⟨t⟩⟩ := b.symm
  let : Projective (𝟙_ C) := FusionCategory.projective ℂ _
  let ss := ex.semisimple ℂ
  let M : SemisimpleModuleModel.{0} ℂ C := ⟨N,ss,t.nonempty_simples ss,t.indecomposable ss⟩
  have rank : Nat.card (SimpleClass N) = 2 :=
    (h.along_rank H t ex).symm.trans ((h.along t ex).rank_two_iff_noncommutative_seven.mpr seven)
  refine ⟨h,M,h.regular H,(H.actionRow_iff M _).mp ?_,⟨t⟩⟩
  have eq := (H.actionRow_rank (moduleClass M)).trans rank
  revert eq
  cases H.actionRow (moduleClass M) <;> decide

end HeckeCenter
end CatLib.MoritaClassification
