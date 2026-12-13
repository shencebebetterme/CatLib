module

public import CatLib.FusionCategory.Frobenius.FiltrationEstimate
public import CatLib.NumberTheory.FinitePlaceNonarchimedean

/-! # The remaining local constructions for Theorem 1.1

The extension of a place can be chosen separately for each test.
All the conditions below are in the source categories, on the
presentations of words, or in the filtration comparison of §7.
-/

@[expose] public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField DiagonalObject
open scoped NNReal
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass E)]
    (p : PivotalStructure C) (w : AbsoluteValue ℂ ℝ≥0)

/-- The source of the word presentations may be any fusion category
with a strong monoidal linear functor. The intended source in §8 is a
product of two copies of the center with opposite tensor in one factor. -/
def HasFilteredPresentation (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    [T.tensor.obj.Monoidal] {Word : E → Prop} (s : WordMoves Word) : Prop :=
  ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D) (_ : Fintype (SimpleClass D))
    (F : D ⥤ E) (_ : F.Additive) (_ : F.Linear ℂ) (_ : F.Monoidal)
    (q : PivotalStructure D) (n : SourceNorm q w) (a : IntegralPresentation F s n.r),
    ∀ (ha : IsNonarchimedean w) (u : ∀ j : SimpleClass E, generatorPair T ⟶ j.rep),
      (∀ j, Epi (u j)) → ∀ t : WordCoordinates s (delignePivotal ℂ T p) w,
        (∀ {A B} (f : A ⟶ B), t.b f = ((n.frames a ha).target (delignePivotal ℂ T p) ha).b f) →
        t.HasFiltrations (obj ℂ T) (fun _ ↦ generatorPair T) u

/-- A simultaneous choice of source norms, structural maps, transfer to
words and comparison of filtrations. There is no condition on the size
of the diagonal or its powers. -/
def HasLocalConstruction : Prop :=
  ∃ (E : Type 1) (_ : Category.{0} E) (_ : FusionCategory ℂ E) (_ : Fintype (SimpleClass E))
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) (_ : T.tensor.obj.Monoidal)
    (Word : E → Prop) (s : WordMoves Word)
    (c : SourceNorm (centerPivotal p) w) (Allowed : Center C → Prop),
    SourceMoves p c.r ∧ PairMoves ℂ T s c.r Allowed ∧
    (∀ j : SimpleClass (Center C), Allowed j.rep) ∧ Allowed (centralGenerator C) ∧
    StructuralMoves s (delignePivotal ℂ T p) ∧ HasFilteredPresentation p w T s

theorem HasLocalConstruction.contractive (hp : p.IsSpherical)
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ x : K, (w (x : ℂ) : ℝ) = v x) (build : HasLocalConstruction p w) :
    HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w := by
  obtain ⟨E, _, _, _, T, _, Word, s, c, Allowed, h, d, simple, gen, m,
    D, _, _, _, F, _, _, _, q, n, a, paths⟩ := build
  have ha := nonarchimedean_of_finitePlace v w hw
  exact contractive_of_filtrations n a ha T v hw p hp c h d simple gen m (paths ha)

/-- It suffices to construct the local data on the finite exceptional
set of each spherical category. -/
def LocalConstructions : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C), p.IsSpherical → ∀ v ∈ exceptionalPlaces p,
      ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ a : pivotalDimensionField p, (w (a : ℂ) : ℝ) = v a) ∧
        HasLocalConstruction p w

theorem LocalConstructions.exceptional (h : LocalConstructions) (hp : p.IsSpherical) :
    ExceptionalTraceEstimates p := by
  intro v hv
  obtain ⟨w, hw, b⟩ := h C p hp v hv
  exact ⟨w, hw, b.contractive p w hp v hw⟩

theorem LocalConstructions.centralBounds (h : LocalConstructions) : AllCentralBounds :=
  fun _ _ _ _ r hr ↦ centralBounds_of_exceptional_traces r (h.exceptional r hr)

theorem divisibility_of_local_constructions (h : LocalConstructions)
    (A : Type*) [Category* A] [FusionCategory ℂ A] : Divisibility A :=
  divisibility_of_central_bounds h.centralBounds A

end CatLib.Frobenius
