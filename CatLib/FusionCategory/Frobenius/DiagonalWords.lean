/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:33:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalConstruction
import all CatLib.FusionCategory.Frobenius.LocalTrace

/-! # The diagonal estimate with specified presentations

The expansion of the iterates only uses a tensor-closed set of
central objects and the joining maps on their pairs. Closing the
trace requires two further maps at the chosen generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {Word : E → Prop} (s : WordMoves Word) {w : AbsoluteValue ℂ ℝ≥0}
    (p : PivotalStructure C) {Allowed : Center C → Prop}

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass E)]
local notation "V" => centralGenerator C
local notation "H" => pair ℂ T
local notation "B₀" => obj ℂ T
local notation "J" => T.tensor.obj

structure DiagonalWords (Allowed : Center C → Prop) : Prop where
  simple : ∀ j : SimpleClass (Center C), Allowed j.rep
  start : Allowed (((V)ᘁ : Center C) ⊗ V)
  tensor : ∀ {A B : Center C}, Allowed A → Allowed B → Allowed (A ⊗ B)
  pair : ∀ {A : Center C}, Allowed A → Word (H A.1)
  join : ∀ {A B : Center C}, Allowed A → Allowed B → s.good (join ℂ T A.1 B.1)
  generator : Word (generatorPair T)
  left : Word ((J).obj ((V).1,mop (𝟙_ C)))
  right : Word ((J).obj (𝟙_ C,mop (V).1))
  enter : s.good (entrance ℂ T p (V).1)
  exit : s.good (exitWire ℂ T (V).1)

variable {s} {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a) (b : DiagonalWords T s p Allowed)
    {δ : ℂ} (hδ : δ ≠ 0) (hc : ClearedRows ℂ T s Allowed δ)

include hw b hδ hc

omit [Fintype (SimpleClass E)] in
theorem DiagonalWords.trace {r : PivotalStructure E} (t : WordCoordinates s r w)
    (hs : t.norm.DirectSumBounds) (hl : t.norm.HasScalarLifts B₀)
    {U : Center C} (hU : Allowed U) :
    t.norm.size (actionPartialTrace r (action ℂ T U.1)) ≤ 1 := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨W,hW,q,i,hi⟩ := generator_word_retract T b.generator hs.word B₀
  have hu := b.pair hU
  have shifts := t.norm.hasControlledShifts hs w
    (fun m hm _ _ => exists_pow_between_of_finitePlace v w hw m hm)
    t.norm_scalar hu hW (action ℂ T U.1) q i hi
  let Z (j : SimpleClass (Center C)) := H j.rep.1 ⊗ W
  have hZ (j) : Word (Z j) := s.tensor (b.pair (b.simple j)) hW
  refine t.norm.trace_le_one_of_expansion hu hW hl shifts Z hZ
    (fun j => H j.rep.1 ◁ q ≫ action ℂ T j.rep.1 ≫ i) (1 / w δ) ?_
  intro m hm
  obtain ⟨n,j,g,hg,eq⟩ := expansion ℂ T s b.pair b.tensor b.join hc hU hW q i m hm
  refine ⟨n,j,g,fun a => ?_,eq⟩
  have h := t.norm_good (hg a)
  rw [t.norm_scalar (WordCoordinates.actionWord_mem s hu hW m) (hZ (j a))] at h
  exact (le_div_iff₀' (w.pos hδ)).mpr h

theorem DiagonalWords.contractive (hp : p.IsSpherical)
    (m : StructuralMoves s (delignePivotal ℂ T p))
    (a : HasIntegralPresentation w s)
    (hs : HasSphericalCompleteness w) (hr : Function.Surjective w) :
    HasContractiveDiagonal p (V).1 (sumSquares p) w := by
  obtain ⟨D,_,_,_,F,_,_,_,q,n,⟨a⟩⟩ := a
  obtain ⟨u,hu⟩ := exists_covers T
  let : ∀ j, Epi (u j) := hu
  obtain ⟨t,h₁,h₂⟩ := m.coordinates_of_presentation n a
    (nonarchimedean_of_finitePlace v w hw) hs hr (obj_nonzero T) b.generator u
  refine ⟨E,inferInstance,inferInstance,T,delignePivotal ℂ T p,Word,t.norm,t.norm_scalar,
    b.generator,?_⟩
  have ht := DiagonalWords.trace T p v hw b hδ hc t h₁ h₂ b.start
  have he := (closeEquiv_le ℂ T p (V).1 t.norm b.generator b.left b.right (b.pair b.start)
    (t.norm_good b.enter) (t.norm_good b.exit) _).trans ht
  change t.norm.size (closeEquiv ℂ T p (V).1 (actionPartialTrace (delignePivotal ℂ T p)
    (action ℂ T (((V).1ᘁ : C) ⊗ (V).1)))) ≤ 1 at he
  rw [close_partialTrace ℂ T p _ hp (fun X _ => delignePivotal_left ℂ T p X)
    (fun Y _ => delignePivotal_right ℂ T p hp Y) (V).1] at he
  exact he

end CatLib.Frobenius.DiagonalObject
