/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:14:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PresentationEstimate
public import CatLib.FusionCategory.Frobenius.SphericalPlace

/-! # A local criterion for Theorem 1.1

The extension of a place can be chosen separately for each test.
Once the source norms and word presentations are given, the scalar
lifts of §7 and the diagonal power bounds of §8 are consequences.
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
def HasIntegralPresentation {Word : E → Prop} (s : WordMoves Word) : Prop :=
  ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D) (_ : Fintype (SimpleClass D))
    (F : D ⥤ E) (_ : F.Additive) (_ : F.Linear ℂ) (_ : F.Monoidal)
    (q : PivotalStructure D) (n : SourceNorm q w), Nonempty (IntegralPresentation F s n.r)

/-- The source norms, transfer to words and compatible structural maps. -/
def HasLocalConstruction : Prop :=
  ∃ (E : Type 1) (_ : Category.{0} E) (_ : FusionCategory ℂ E) (_ : Fintype (SimpleClass E))
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) (_ : T.tensor.obj.Monoidal)
    (Word : E → Prop) (s : WordMoves Word)
    (c : SourceNorm (centerPivotal p) w) (Allowed : Center C → Prop),
    SourceMoves p c.r ∧ PairMoves ℂ T s c.r Allowed ∧
    (∀ j : SimpleClass (Center C), Allowed j.rep) ∧ Allowed (centralGenerator C) ∧
    StructuralMoves s (delignePivotal ℂ T p) ∧ HasIntegralPresentation w s

theorem HasLocalConstruction.contractive (hp : p.IsSpherical)
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ x : K, (w (x : ℂ) : ℝ) = v x) (hc : HasSphericalCompleteness w)
    (hr : Function.Surjective w) (build : HasLocalConstruction p w) :
    HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w := by
  obtain ⟨E, _, _, _, T, _, Word, s, c, Allowed, h, d, simple, gen, m,
    D, _, _, _, F, _, _, _, q, n, ⟨a⟩⟩ := build
  have ha := nonarchimedean_of_finitePlace v w hw
  exact contractive_of_presentation n a ha T v hw p hp c h d simple gen m hc hr

/-- It suffices to construct the local data on the finite exceptional
set of each spherical category. -/
def LocalConstructions : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C), p.IsSpherical → ∀ v ∈ exceptionalPlaces p,
      ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ a : pivotalDimensionField p, (w (a : ℂ) : ℝ) = v a) ∧
        HasSphericalCompleteness w ∧ Function.Surjective w ∧ HasLocalConstruction p w

/-- It suffices to provide integral presentations for valued fields of
the indicated kind. Existence of the required extension is proved. -/
theorem LocalConstructions.of_presentations
    (build : ∀ (A : Type 1) [Category.{0} A] [FusionCategory ℂ A] [Fintype (SimpleClass A)]
      (r : PivotalStructure A), r.IsSpherical → ∀ v ∈ exceptionalPlaces r,
        ∀ a : AbsoluteValue ℂ ℝ≥0, (∀ x : pivotalDimensionField r, (a (x : ℂ) : ℝ) = v x) →
          IsNonarchimedean a → HasSphericalCompleteness a → Function.Surjective a →
          HasLocalConstruction r a) : LocalConstructions := by
  intro A _ _ _ r hs v hv
  obtain ⟨a,ha,hn,hc,hr⟩ := exists_spherical_of_finitePlace v
  exact ⟨a,ha,hc,hr,build A r hs v hv a ha hn hc hr⟩

theorem LocalConstructions.exceptional (h : LocalConstructions) (hp : p.IsSpherical) :
    ExceptionalTraceEstimates p := by
  intro v hv
  obtain ⟨w, hw, hc, hr, b⟩ := h C p hp v hv
  exact ⟨w, hw, b.contractive p w hp v hw hc hr⟩

theorem LocalConstructions.centralBounds (h : LocalConstructions) : AllCentralBounds :=
  fun _ _ _ _ r hr ↦ centralBounds_of_exceptional_traces r (h.exceptional r hr)

theorem divisibility_of_local_constructions (h : LocalConstructions)
    (A : Type*) [Category* A] [FusionCategory ℂ A] : Divisibility A :=
  divisibility_of_central_bounds h.centralBounds A

end CatLib.Frobenius
