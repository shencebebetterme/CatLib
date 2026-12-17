/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:12:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedTests
public import CatLib.FusionCategory.Frobenius.PortArities

/-! # From integral links to the complete contractions of Lemma 5.2

This uses all word operations and all balanced lists of their
occurrences. Only the fixed arrows require a choice of ribbon diagrams.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
open FusionTree
variable [IsAlgClosed k] {I S : Type} {L : I → C} (marks : ∀ i, Mark (L i))
    {d : FusionTree I × FusionTree I → ℕ} (a : Lattice k L d)
    (p : PivotalStructure C) (R : ExtraArrows C) (w : AbsoluteValue k ℝ≥0)
    (δ : k) (ar : S → Arrow L)

def mark : ∀ x : FusionTree I, Mark (x.obj L)
  | .leaf i => marks i
  | .node x y => (mark x).prod (mark y)

def wordPorts (t : FusionTree I × FusionTree I) : Bundle C (Fin (d t)) :=
  Mark.channel p (mark marks t.1) (mark marks t.2) (a t.1 t.2)

def Fixed : Prop :=
  ∀ s, (mark marks (ar s).src).Good (mark marks (ar s).tgt) p R w (ar s).hom

theorem operations_on_ports (hδ : δ ≠ 0) (hf : Fixed marks p R w ar) (s : Op I S) :
    OnPorts (wordPorts marks a p) p R w δ (operations a p δ ar s) := by
  cases s with
  | id x =>
    obtain ⟨F,hF,ht⟩ := Mark.constant (p := p) (R := R) (w := w)
      (mark marks x) (mark marks x) (a x x) (𝟙 _) (Mark.identity _)
    exact OnPorts.constant (x,x) (a x x) (𝟙 _) hF ht
  | fixed s =>
    obtain ⟨F,hF,ht⟩ := Mark.constant _ _ (a _ _) _ (hf s)
    exact OnPorts.constant ((ar s).src,(ar s).tgt) (a _ _) (ar s).hom hF ht
  | comp x y z =>
    obtain ⟨F,hF,ht⟩ := Mark.composition (p := p) (R := R) (w := w)
      (mark marks x) (mark marks y) (mark marks z) (a x y) (a y z) (a x z)
    exact OnPorts.bilinear (x,y) (y,z) (x,z) (a x y) (a y z) (a x z)
      (Linear.comp (S := k) _ _ _) hF ht
  | tensor x y z t =>
    obtain ⟨F,hF,ht⟩ := Mark.parallel (p := p) (R := R) (w := w)
      (mark marks x) (mark marks y) (mark marks z) (mark marks t)
      (a x y) (a z t) (a (node x z) (node y t))
    exact OnPorts.bilinear (x,y) (z,t) (node x z,node y t) (a x y) (a z t)
      (a (node x z) (node y t)) (tensorHomLinear₂ k _ _ _ _) hF ht
  | trace x y =>
    obtain ⟨F,hF,ht⟩ := Mark.trace (p := p) (R := R) (w := w)
      (mark marks x) (mark marks y) (a x y) (a y x)
    exact OnPorts.pairing (x,y) (y,x) (a x y) (a y x)
      ((Linear.comp (S := k) _ _ _).compr₂ (comparisonTrace k p.iso (x.obj L))) hF ht
  | inverse x y =>
    obtain ⟨F,hF,ht⟩ := Mark.inverse (p := p) (R := R) (w := w)
      (mark marks x) (mark marks y) (a x y) (a y x)
    exact OnPorts.twoOutput (x,y) (y,x) (a x y) (a y x) hδ (inversePairing p (a x y)) hF ht

variable [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular k)

include hm in
theorem word_diagrams (hw : IsNonarchimedean w)
    (hd : (∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) = δ)
    (hL : IntegralLinks k r.toBraidingTwist.toPivotal R)
    (hf : Fixed marks r.toBraidingTwist.toPivotal R w ar) :
    LocalTensor.DiagramBounds (operations a r.toBraidingTwist.toPivotal δ ar) δ w := by
  subst δ
  refine diagram_bounds _ hw hL (Y := wordPorts marks a r.toBraidingTwist.toPivotal)
    (fun i => ?_) (operations_on_ports marks a _ R w _ ar
      (ribbonGlobalDimension_ne_zero_over k r hm) hf)
  exact Mark.resolved _ _ _ r hm hw

end CatLib.Frobenius.Contraction
