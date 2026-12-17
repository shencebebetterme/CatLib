/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:12:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActionEstimate
public import CatLib.FusionCategory.Frobenius.DeligneSpherical
public import CatLib.FusionCategory.Frobenius.FiltrationLift

/-! # From the filtration comparison to the bound on the diagonal

Combine the source and target constructions with the explicit module
action. The filtration problem concerns quotients onto one object, and a
single fixed pair provides the simple covers in the multiplicity norms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Limits
open scoped NNReal
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E]
    {Word : E → Prop} {s : WordMoves Word} {w : AbsoluteValue ℂ ℝ≥0}

/-- Structural arrows in the image, including sums of words. -/
structure StructuralMoves (s : WordMoves Word) (r : PivotalStructure E) : Prop where
  cup : ∀ {A}, Word A → s.good (η_ A (Aᘁ))
  eval : ∀ {A}, Word A → s.good (ε_ A (Aᘁ))
  leftInv : ∀ {A}, Word A → s.good (λ_ A).inv
  right : ∀ {A}, Word A → s.good (ρ_ A).hom
  rightInv : ∀ {A}, Word A → s.good (ρ_ A).inv
  cap : ∀ {A}, Word A → s.good (pivotalCap r A)
  sums : ∀ {m : ℕ} (U : Fin m → E), (∀ j, Word (U j)) → Word (⨁ U)
  incl : ∀ {m : ℕ} (U : Fin m → E), (∀ j, Word (U j)) → ∀ j, s.good (biproduct.ι U j)
  proj : ∀ {m : ℕ} (U : Fin m → E), (∀ j, Word (U j)) → ∀ j, s.good (biproduct.π U j)

variable [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]
  {F : D ⥤ E} [F.Additive] [F.Linear ℂ] [F.Monoidal]
  {q : PivotalStructure D} (n : SourceNorm q w) (a : IntegralPresentation F s n.r)
  (ha : IsNonarchimedean w) {r : PivotalStructure E}

/-- Apply §7 to the coordinates of §6. We need paths only for the
coordinates descended from this source, with this fixed family of covers. -/
theorem StructuralMoves.coordinates (m : StructuralMoves s r) {B G : E}
    (hn : 𝟙 B ≠ 0) (hg : Word G)
    (u : ∀ j : SimpleClass E, G ⟶ j.rep) [∀ j, Epi (u j)]
    (paths : ∀ t : WordCoordinates s r w,
      (∀ {A B} (f : A ⟶ B), t.b f = ((n.frames a ha).target r ha).b f) →
      t.HasFiltrations B (fun _ ↦ G) u) :
    ∃ t : WordCoordinates s r w, t.norm.DirectSumBounds ∧ t.norm.HasScalarLifts B := by
  obtain ⟨t, ht, lift⟩ := (n.frames a ha).exists_coordinates_with_lifts r ha m.cup m.eval
    m.leftInv m.right m.rightInv m.cap (D := fun _ ↦ G) (fun _ ↦ hg) u
  exact ⟨t, t.sums m.sums m.incl m.proj, lift B hn (paths t ht)⟩

namespace DiagonalObject

variable [Fintype (SimpleClass C)] (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
local notation "J" => T.tensor.obj

omit [Fintype (SimpleClass E)] in
/-- Nonvanishing follows just by testing the representing isomorphism
on the unit constraints. -/
theorem obj_nonzero : 𝟙 (obj ℂ T) ≠ 0 := by
  let e := evaluate ℂ T (𝟙_ C) (𝟙_ C)
  let f := (λ_ (𝟙_ C)).hom
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  intro h
  have hf : e.symm f = 0 := by rw [← Category.comp_id (e.symm f), h, comp_zero]
  have hz : f = 0 := e.symm.injective (hf.trans (map_zero _).symm)
  exact id_nonzero (𝟙_ C) (by rw [← (λ_ (𝟙_ C)).inv_hom_id, show (λ_ (𝟙_ C)).hom = 0 from hz,
    comp_zero])

/-- The generator pair used both for the filtration metrics and for
the finite retract in the partial trace estimate. -/
def generatorPair : E := (J).obj ((centralGenerator C).1, mop (centralGenerator C).1)

omit [Fintype (SimpleClass E)] in
theorem exists_covers : ∃ u : ∀ j : SimpleClass E, generatorPair T ⟶ j.rep, ∀ j, Epi (u j) := by
  choose u i hi using fun j : SimpleClass E ↦ simple_generator_cover T j.rep
  exact ⟨u, fun j ↦ epi_of_epi_fac (hi j)⟩

variable [T.tensor.obj.Monoidal]
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ x : K, (w (x : ℂ) : ℝ) = v x)
    (p : PivotalStructure C) (hp : p.IsSpherical)
    {Allowed : Center C → Prop} (c : SourceNorm (centerPivotal p) w)
    (h : SourceMoves p c.r) (d : PairMoves ℂ T s c.r Allowed)
    (simple : ∀ j : SimpleClass (Center C), Allowed j.rep)
    (gen : Allowed (centralGenerator C))

include hw hp h d simple gen in
/-- Given filtration paths, the regular module, product pivot, scalar
lifting and expansion of powers yield the diagonal estimate. -/
theorem contractive_of_filtrations (m : StructuralMoves s (delignePivotal ℂ T p))
    (paths : ∀ u : ∀ j : SimpleClass E, generatorPair T ⟶ j.rep, (∀ j, Epi (u j)) →
      ∀ t : WordCoordinates s (delignePivotal ℂ T p) w,
        (∀ {A B} (f : A ⟶ B), t.b f = ((n.frames a ha).target (delignePivotal ℂ T p) ha).b f) →
        t.HasFiltrations (obj ℂ T) (fun _ ↦ generatorPair T) u) :
    HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w := by
  obtain ⟨u, hu⟩ := exists_covers T
  let : ∀ j, Epi (u j) := hu
  obtain ⟨t, hs, hl⟩ := m.coordinates n a ha (obj_nonzero T) (G := generatorPair T)
    (d.words gen gen) u (paths u hu)
  exact contractive T t v hw p c h d simple gen hp (fun X _ ↦ delignePivotal_left ℂ T p X)
    (fun Y _ ↦ delignePivotal_right ℂ T p hp Y) hs hl gen

end DiagonalObject
end CatLib.Frobenius
