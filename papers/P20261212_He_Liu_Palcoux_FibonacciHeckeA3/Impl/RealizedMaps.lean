/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:51:56 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ProfileMaps
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MoritaClass
public import CatLib.FusionCategory.Morita.ProfileRetract

/-! # Realization of the map table

The rank counts supply the three initial actions needed to realize
every marked profile except rank six.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory Actions SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace Classification
variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (a : Classification C) (H : HeckeRules C) (h : HeckeCenter C)

include a in
private theorem lift_of_unique_rank (r : Model) (t : Row)
    (only : ∀ s : Model, s.rank = t.moduleRank → s = r) : r.HasLift H.e := by
  have pos : 0 < Nat.card (RankFiber C t.moduleRank) := by
    rw [a.counts]
    cases t <;> decide
  obtain ⟨⟨x,rank⟩⟩ := (Nat.card_pos_iff.mp pos).1
  exact (H.nonempty_fiber_iff r).mp ⟨⟨x, only _ ((H.actionRow_rank x).trans rank)⟩⟩

include a h in
/-- All nine surviving marked profiles are realized by separable algebras. -/
theorem profile_iff (r : Model) : GoldenRatio.HasAlgebra H.e r.profile ↔ r ≠ .r6 := by
  constructor
  · rintro ha rfl
    exact (h.no_six H).false ((H.fiber_algebra_iff _).mpr ha).some
  · intro hr
    apply (r.hasLift_iff H.e H.unit H.sd H.fusion).mp
    apply Model.all_lifts_of_two_four_ten H.e H.unit H.sd H.fusion _ _ _ r hr
    · exact a.lift_of_unique_rank H .r2 .r2 (by intro s; cases s <;> decide)
    · exact a.lift_of_unique_rank H .r4 .r4 (by intro s; cases s <;> decide)
    · exact a.lift_of_unique_rank H .r10 .r10 (by intro s; cases s <;> decide)

include a h in
/-- Choose one algebra for every realized marking at once. All Hom sets
with source rank at least eight are then given by the same finite relation. -/
theorem realize_map_table :
    ∃ X : {r : Model // r ≠ .r6} → Mon C,
      (∀ r, IsSeparableAlgebraObject (X r).X ∧
        GoldenRatio.HasMultiplicities H.e r.val.profile (X r).X) ∧
      ∀ r s, 8 ≤ r.val.rank → Subsingleton (X r ⟶ X s) ∧
        (Nonempty (X r ⟶ X s) ↔ r.val.CanEmbed s.val) := by
  have ex (r : {r : Model // r ≠ .r6}) := (a.profile_iff H h r.val).mpr r.property
  unfold GoldenRatio.HasAlgebra at ex
  choose X hx using ex
  exact ⟨X, fun r => ⟨(hx r).1,(hx r).2.2⟩, fun r s =>
    h.profile_maps H r.val s.val _ _ (hx r).1 (hx s).1 (hx r).2.2 (hx s).2.2⟩

include a h in
/-- A realized summand of carriers for which there is no algebra map. -/
theorem summand_without_map :
    ∃ X Y : Mon C, IsSeparableAlgebraObject X.X ∧ IsSeparableAlgebraObject Y.X ∧
      GoldenRatio.HasMultiplicities H.e Model.r16.profile X.X ∧
      GoldenRatio.HasMultiplicities H.e Model.r8.profile Y.X ∧
      (∃ i : X.X ⟶ Y.X, ∃ p : Y.X ⟶ X.X, i ≫ p = 𝟙 X.X) ∧ IsEmpty (X ⟶ Y) := by
  obtain ⟨X,sx,_,ox⟩ := (a.profile_iff H h .r16).mpr (by decide)
  obtain ⟨Y,sy,_,oy⟩ := (a.profile_iff H h .r8).mpr (by decide)
  refine ⟨X,Y,sx,sy,ox,oy,?_,?_⟩
  · apply MixedGram.retract_of_multiplicity_le ℂ X.X Y.X
    intro s
    obtain ⟨i,rfl⟩ := H.e.surjective s
    rw [ox,oy]
    exact (show ∀ j, Model.r16.profile j ≤ Model.r8.profile j by decide +kernel) i
  · have no : ¬ Model.r16.CanEmbed .r8 := by unfold Model.CanEmbed; decide
    exact ⟨fun f => no ((h.profile_maps H .r16 .r8 X Y sx sy ox oy (by decide)).2.mp ⟨f⟩)⟩

end Classification

open MonoidalCategory
attribute [local instance] endofunctorMonoidalCategory

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)
    {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [IsIdempotentComplete B]
    {V : Horizontal.Vertex → B} {G : B ⥤ B} [G.Additive] [G.Linear ℂ]
    {g : Connection.Vertical V G Horizontal.edge}
    {L : A.carrier ⥤ B ⥤ B} [L.LaxMonoidal]
    (J : Horizontal.Corner g (fun i => (P.e i).rep) L)
    (positive : IsPseudoUnitary A.carrier)

include J positive

/-- The principal category has a Morita partner with two connected
separable algebras for which the first carrier is a retract of the
second and no unital algebra map exists in that direction. -/
theorem Principal.summand_without_map :
    ∃ D : FusionModel.{0,0,0} ℂ, D.tensorClass ∈ moritaClass ℂ A.carrier ∧
      ∃ H : HeckeRules D.carrier, ∃ X Y : Mon D.carrier,
        IsSeparableAlgebraObject X.X ∧ IsSeparableAlgebraObject Y.X ∧
        GoldenRatio.HasMultiplicities H.e Model.r16.profile X.X ∧
        GoldenRatio.HasMultiplicities H.e Model.r8.profile Y.X ∧
        (∃ i : X.X ⟶ Y.X, ∃ p : Y.X ⟶ X.X, i ≫ p = 𝟙 X.X) ∧ IsEmpty (X ⟶ Y) := by
  obtain ⟨M,_,⟨H⟩,pu⟩ := P.hecke_dual J positive
  obtain ⟨h⟩ := P.exceptional_center positive
  obtain ⟨a,_⟩ := theorem1_1 P J positive H pu
  refine ⟨M.partner, ?_, H, a.summand_without_map H (h.partner M)⟩
  rw [← range_dualClass]
  exact ⟨moduleClass M,rfl⟩

end CatLib.MoritaClassification
