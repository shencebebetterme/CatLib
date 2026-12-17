/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:07:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftClosure
public import CatLib.FusionCategory.Frobenius.PairSource

/-! # Comparing the target word presentations with the lifted pairs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) (w : AbsoluteValue ℂ ℝ≥0)
local notation "J" => T.tensor.obj

namespace PairSource
open DiagonalObject
variable {T w} [T.tensor.obj.Monoidal] {δ : ℂ} (M : PairSource T w δ)
    {Word : E → Prop} {s : WordMoves Word}
    (a : IntegralPresentation M.F s M.n.r)

def Saturated : Prop :=
  ∀ {X Y} (hx : Word X) (hy : Word Y) (f : X ⟶ Y)
    (g : a.src hx ⟶ a.src hy), M.n.r g ≤ 1 →
    M.F.map g = (a.iso hx).hom ≫ f ≫ (a.iso hy).inv → s.good f

def Matches (A : Center C) (h : Word (pair ℂ T A.1)) : Prop :=
  ∃ e : a.src h ≅ M.src A,
    M.n.r e.hom ≤ 1 ∧ M.n.r e.inv ≤ 1 ∧ M.F.map e.hom ≫ (M.iso A).hom = (a.iso h).hom

omit [T.tensor.obj.Monoidal] in
theorem accepts (ha : M.Saturated a) {A B : Center C}
    {hA : Word (pair ℂ T A.1)} {hB : Word (pair ℂ T B.1)}
    (eA : M.Matches a A hA) (eB : M.Matches a B hB)
    (f : pair ℂ T A.1 ⟶ pair ℂ T B.1) (g : M.src A ⟶ M.src B) (hg : M.n.r g ≤ 1)
    (he : M.F.map g = (M.iso A).hom ≫ f ≫ (M.iso B).inv) : s.good f := by
  obtain ⟨u,hu,_,eu⟩ := eA
  obtain ⟨v,_,hv,ev⟩ := eB
  refine ha hA hB f (u.hom ≫ g ≫ v.inv) ?_ ?_
  · exact (M.n.comp_le _ _).trans (mul_le_one' hu ((M.n.comp_le _ _).trans (mul_le_one' hg hv)))
  · apply (cancel_mono (a.iso hB).hom).mp
    rw [M.F.map_comp,M.F.map_comp,Category.assoc,Category.assoc,← ev,← M.F.map_comp_assoc v.inv v.hom,
      Iso.inv_hom_id,M.F.map_id,Category.id_comp,he]
    rw [Category.assoc (a.iso hA).hom, Category.assoc f, ev, Iso.inv_hom_id, Category.comp_id,
      Category.assoc (M.iso A).hom,Category.assoc f,Iso.inv_hom_id,Category.comp_id,← eu,
      Category.assoc]

variable [Fintype (SimpleClass C)] (p : PivotalStructure C)
    {Allowed : Center C → Prop} (b : DiagonalWords T s p Allowed)

include b in
theorem cleared (ha : M.Saturated a)
    (hm : ∀ A (h : Allowed A), M.Matches a A (b.pair h)) :
    ClearedRows ℂ T s Allowed δ := by
  obtain ⟨r,hr⟩ := M.rows
  intro A hA
  refine ⟨r A,fun j => ?_⟩
  obtain ⟨g,hg,e⟩ := hr A j
  exact M.accepts a ha (hm _ hA) (hm _ (b.simple _)) _ g hg e

omit [Fintype (SimpleClass C)] in
theorem structural_close (m : StructuralMoves s (delignePivotal ℂ T p)) :
    StructuralMoves (IntegralPresentation.closure M.n a) (delignePivotal ℂ T p) where
  cup hx := IntegralPresentation.of_good M.n a s.unit (s.tensor hx (s.dual hx)) (m.cup hx)
  eval hx := IntegralPresentation.of_good M.n a (s.tensor (s.dual hx) hx) s.unit (m.eval hx)
  leftInv hx := IntegralPresentation.of_good M.n a hx (s.tensor s.unit hx) (m.leftInv hx)
  right hx := IntegralPresentation.of_good M.n a (s.tensor hx s.unit) hx (m.right hx)
  rightInv hx := IntegralPresentation.of_good M.n a hx (s.tensor hx s.unit) (m.rightInv hx)
  cap hx := IntegralPresentation.of_good M.n a (s.tensor hx (s.dual hx)) s.unit (m.cap hx)
  sums := m.sums
  incl U h i := IntegralPresentation.of_good M.n a (h i) (m.sums U h) (m.incl U h i)
  proj U h i := IntegralPresentation.of_good M.n a (m.sums U h) (h i) (m.proj U h i)

include b in
theorem diagonal_close : DiagonalWords T (IntegralPresentation.closure M.n a) p Allowed where
  simple := b.simple
  start := b.start
  tensor := b.tensor
  pair := b.pair
  join hx hy := IntegralPresentation.of_good M.n a (s.tensor (b.pair hx) (b.pair hy))
    (b.pair (b.tensor hy hx)) (b.join hx hy)
  generator := b.generator
  left := b.left
  right := b.right
  enter := IntegralPresentation.of_good M.n a b.generator
    (s.tensor b.left (s.tensor (b.pair b.start) b.right)) b.enter
  exit := IntegralPresentation.of_good M.n a
    (s.tensor b.left (s.tensor s.unit b.right)) b.generator b.exit

def Compatible : Prop :=
  ∃ (Word : E → Prop) (s : WordMoves Word) (Allowed : Center C → Prop)
    (b : DiagonalWords T s p Allowed) (a : IntegralPresentation M.F s M.n.r),
    StructuralMoves s (delignePivotal ℂ T p) ∧
      ∀ A (h : Allowed A), M.Matches a A (b.pair h)

open NumberField

theorem contractive [Fintype (SimpleClass E)] (hp : p.IsSpherical)
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ z : K, (w (z : ℂ) : ℝ) = v z)
    (hs : HasSphericalCompleteness w) (hu : Function.Surjective w)
    (hδ : δ ≠ 0) (h : M.Compatible p) :
    HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w := by
  obtain ⟨Word,s,Allowed,b,a,m,hm⟩ := h
  let a' := IntegralPresentation.close M.n a
  have ha : M.Saturated a' := fun {_ _} hx hy _ g hg e => ⟨hx,hy,g,hg,e⟩
  have b' := M.diagonal_close a p b
  have r := M.cleared a' p b' ha hm
  let := SimpleClass.fintype ℂ M.D
  exact DiagonalWords.contractive T p v hw b' hδ r hp (M.structural_close a p m)
    ⟨M.D,inferInstance,inferInstance,inferInstance,M.F,inferInstance,inferInstance,
      inferInstance,M.q,M.n,⟨a'⟩⟩ hs hu

end PairSource
end CatLib.Frobenius
