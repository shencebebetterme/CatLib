module

public import CatLib.TQFT.KirbyEvaluation
public import CatLib.FusionCategory.Dimension.CategoricalAmbient

/-!
# The local Kirby slide in an arbitrary natural family

Cut the Kirby component and denote the other open boundary by `V`. A
natural family `b_X : X ⊗ V ⟶ X ⊗ V` describes the operation between the
cuts. Cabling the marked component by `U` replaces `b_X` by `b_(X ⊗ U)`.
The Kirby sum over `X` removes the extra strand from this family, leaving
`𝟙 U` beside the original closure. EGNO Lemma 8.20.3 supplies the
multiplicity-sensitive resolution of the two tensor decompositions.

This local result is stated for open morphisms. Applying a surrounding
diagram preserves the identity. The translation from a geometric band
move to such a cut is a separate question.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib.TQFT
open FusionCenter BraidedFusionTrace
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) {V : C} (b : tensorRight V ⟶ tensorRight V)
local notation "L" => SimpleClass C

/-- A natural endomorphism in the cut color, closed against the weights
`w i` of the simple labels. The unclosed boundary `V` stays open. -/
def weightedClosure (w : L → k) : V ⟶ V :=
  ∑ i : L, w i • p.closeLeft (X := i.rep) (A := V) (B := V) (b.app i.rep)

/-- Run `U` in parallel with the cut strand through `b`, then close only
the cut strand, with coefficient `w i` in the simple channel `i`. -/
def weightedCable (w : L → k) (U : C) : U ⊗ V ⟶ U ⊗ V :=
  ∑ i : L, w i • p.closeLeft (X := i.rep) (A := U ⊗ V) (B := U ⊗ V)
    ((α_ i.rep U V).inv ≫ b.app (i.rep ⊗ U) ≫ (α_ i.rep U V).hom)

/-- For pivotal weights `dᵢ` the cable passes through the weighted cut.
Neither a braiding nor a modularity hypothesis is needed. -/
theorem pivotal_slide (U : C) :
    weightedCable k p b (fun i => pivotalDimension k p i.rep) U =
      U ◁ weightedClosure k p b (fun i => pivotalDimension k p i.rep) := by
  let S : ClosedSimpleClasses k C := ⊤
  let A : S.Category := ⟨U, by rw [show S = ⊤ from rfl, ClosedSimpleClasses.property_top]; trivial⟩
  let t := CategoryTheory.Functor.whiskerLeft S.property.ι b
  let e := ClosedSimpleClasses.topLabelEquiv (k := k) (C := C)
  calc
    weightedCable k p b (fun i => pivotalDimension k p i.rep) U =
        S.partialTraceAverage p.iso t A := by
      unfold weightedCable ClosedSimpleClasses.partialTraceAverage
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = U ◁ S.averageOnObject p.iso t := S.partialTraceAverage_eq p.iso t A
    _ = _ := by
      apply congrArg (U ◁ ·)
      unfold weightedClosure ClosedSimpleClasses.averageOnObject
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable [BraidedCategory C] (r : RibbonStructure C)
local notation "Ω" => LinkDiagram.kirbyColor k r
local notation "P" => r.toBraidingTwist.toPivotal

/-- Local handle slide along `Ω`. This equality of open ribbon morphisms
admits arbitrary surrounding maps on the external boundary `U ⊗ V`. -/
theorem kirby_slide (U : C) :
    weightedCable k P b Ω U = U ◁ weightedClosure k P b Ω := by
  have d : Ω = fun i : L => pivotalDimension k P i.rep := by
    funext i
    exact ribbonTrace_id_eq_pivotalDimension k r i.rep
  rw [d]
  exact pivotal_slide k P b U

/-- The opposite orientation uses `Uᘁ` on the parallel strand. -/
theorem kirby_slide_reverse (U : C) :
    weightedCable k P b Ω (Uᘁ : C) = (Uᘁ : C) ◁ weightedClosure k P b Ω :=
  kirby_slide k b r _

/-- Apply a surrounding linear operation `E` to the open boundaries.
The two sums close the same exterior before and after the local slide. -/
theorem kirby_slide_context (U : C) {W : Type*} [AddCommMonoid W] [Module k W]
    (E : (U ⊗ V ⟶ U ⊗ V) →ₗ[k] W) :
    ∑ i : L, Ω i • E ((P).closeLeft (X := i.rep) (A := U ⊗ V) (B := U ⊗ V)
        ((α_ i.rep U V).inv ≫ b.app (i.rep ⊗ U) ≫ (α_ i.rep U V).hom)) =
      ∑ i : L, Ω i • E (U ◁ (P).closeLeft (X := i.rep) (A := V) (B := V) (b.app i.rep)) := by
  have h := congrArg E (kirby_slide k b r U)
  simpa only [weightedCable, weightedClosure, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    map_sum, map_smul] using h

end CatLib.TQFT
