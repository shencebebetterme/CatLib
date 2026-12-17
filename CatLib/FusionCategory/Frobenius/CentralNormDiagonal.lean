/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:31:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralJoin

/-! # The partial trace of every central word (Lemma 8.2)

Construct one target norm and use it for every choice of central word.
The rows and the diagonal tensor comparisons are produced from the
source lattice. This argument only needs a surjective absolute value,
without choosing a number field or finite place.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  Abelian.hasFiniteBiproducts preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace DiagonalObject.MarkedPowers

variable {C E : Type 1} [Category.{0} C] [Category.{0} E] [FusionCategory ℂ C]
    [FusionCategory ℂ E] [Fintype (SimpleClass C)]
    {T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E} [T.tensor.obj.Monoidal]
    {P : TargetTags ℂ E} {U : Center C} (a : MarkedPowers T P U)
    {s : WordMoves P.Word} {w : AbsoluteValue ℂ ℝ≥0} {r : PivotalStructure P.Obj}

local notation "B" => P.bare (obj ℂ T)

/-- The uniform row estimate implies the partial trace bound for any
surjective absolute value. -/
theorem traceOfSurjective (hw : Function.Surjective w)
    (g : P.Tag (generatorPair T)) {δ : ℂ} (hδ : δ ≠ 0) (h : a.Bounded s δ)
    (t : WordCoordinates s r w) (hs : t.norm.HasWordSums) (hl : t.norm.HasScalarLifts B) :
    t.norm.size (actionPartialTrace r (a.act 0)) ≤ 1 := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨W,hW,q,i,hi⟩ := TargetTags.retract T P g hs B
  have shifts := t.norm.shifts_of_word_sums hs w (by
    intro m hm A R hR
    obtain ⟨u,hu⟩ := hw R
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq u hm
    exact ⟨z, by rw [← map_pow, hz, hu]; exact hR, by rw [← map_pow, hz, hu]⟩)
    t.norm_scalar (a.mem 0) hW (a.act 0) q i hi
  let Z (j : SimpleClass (Center C)) := a.Y j ⊗ W
  have hZ (j) : P.Word (Z j) := s.tensor (a.simple_mem j) hW
  exact trace_of_rows t (a.mem 0) hW hl shifts Z hZ
    (fun j => a.Y j ◁ q ≫ a.simpleAct j ≫ i) hδ (a.expansion h hW q i)

end DiagonalObject.MarkedPowers

namespace CentralLift
open FusionTree FusionTree.Exterior DiagonalObject

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
    [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)
    [e.functor.Monoidal] [e.inverse.Monoidal] [e.counit.IsMonoidal]
    [e.inverse.Additive] [e.inverse.Linear ℂ] [T.tensor.obj.Monoidal]
    [Fintype (SimpleClass C)] {s : FusionTree I} (v : s.obj L ≅ 𝟙_ D)
    (ac : SumFrame.Associators L l w) (ub : SumFrame.Unitors s v l w)
    (t : ∀ i, Partner L i) (ct : SumFrame.DualBounds t v l w)
    (hm : SumFrame.Mates t l w)
    (y : SumFrame L (e.inverse.obj (centralGenerator C)))
    (j : ∀ i : SimpleClass (Center C), SumFrame L (e.inverse.obj i.rep))
    (u : SourceMark.Dual (forget S T e P))

/-- Mark the diagonal pair for each power of an arbitrary word. -/
def diagonalPowers {A : Center C} (x : SumFrame L (e.inverse.obj A)) :
    MarkedPowers T (SourceMark.tags u) A where
  term i := pairMark S T e P (powers e x i) t
  simple i := pairMark S T e P (j i) t

local notation "N" => norm S P hp hw hz hd h
local notation "Q" => SourceMark.tags u

include ac ub ct hm y in
/-- Lemma 8.2. The same target norm bounds the diagonal partial
trace for every central word, with no assumption on iterated actions
or on the arithmetic origin of the valuation. -/
theorem lemma82 (r : PivotalStructure E) (ht : HasSphericalCompleteness w)
    (hr : Function.Surjective w) (c : SourceMark.Coherent (N))
    (hc : SourceMark.Cups (N) u) (b : SourceMark.Central (N) (forget S T e P))
    (hv : SourceMark.Pivotal (N) u r) :
    ∃ a : WordCoordinates (IntegralPresentation.closure (N)
        (SourceMark.presentation (N) u c hc b)) ((Q).pivot r) w,
      a.norm.HasWordSums ∧ a.norm.HasScalarLifts ((Q).bare (obj ℂ T)) ∧
      ∀ (A : Center C) (x : SumFrame L (e.inverse.obj A)),
        a.norm.size (actionPartialTrace ((Q).pivot r)
          ((diagonalPowers S T e P t j u x).act 0)) ≤ 1 := by
  let g := mark S T e P y y
  let := SimpleClass.fintype ℂ P.Obj
  let := SimpleClass.fintype ℂ (Q).Obj
  obtain ⟨z,hz'⟩ := TargetTags.covers T (Q) g
  let : ∀ i, Epi (z i) := hz'
  have hn : 𝟙 ((Q).bare (obj ℂ T)) ≠ 0 := fun h₀ => obj_nonzero T
    ((((Q).eval.map_id _).symm.trans (congrArg (Q).eval.map h₀)).trans ((Q).eval.map_zero _ _))
  obtain ⟨a,hs,hl⟩ := IntegralPresentation.coordinates (N)
    (SourceMark.presentation (N) u c hc b) _ (SourceMark.caps (N) u c hc b r hv)
    (hasSums S P hp hw hz hd h) (SourceMark.covers (N) u c hc b) hw ht hr hn ((Q).word_mem g) z
  refine ⟨a,hs,hl,fun A x => ?_⟩
  refine (diagonalPowers S T e P t j u x).traceOfSurjective hr g hz ?_ a hs hl
  constructor
  · intro i
    have h' := good_join S T e P hp hw hz hd h x (powers e x i) v ac ub t ct
    exact (SourceMark.liftable (N) u c hc b _).mpr ((SourceMark.lifts_word (N) u _ _ _).mpr h')
  · intro i
    obtain ⟨f,hf⟩ := marked_rows S T e P hp hw hz hd h (powers e x i) t hm j
    exact ⟨f,fun k => (SourceMark.liftable (N) u c hc b _).mpr
      ((SourceMark.lifts_word (N) u _ _ _).mpr (hf k))⟩

end CentralLift
end CatLib.Frobenius
