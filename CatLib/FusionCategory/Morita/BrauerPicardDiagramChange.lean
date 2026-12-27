/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:02:40 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram
public import CatLib.CategoryTheory.Monoidal.TensorChainComparison
public import CatLib.FusionCategory.Morita.BrauerPicardNerve
public import CatLib.TensorCategory.Module.TriplePullCoherence

@[expose] public section

/-! # Transport of Brauer–Picard diagrams

A choice of bimodule equivalences on edges and balanced changes of
pairing on triangles pulls back the whole diagram. The same argument
applies on a single group and on the cylinder of a group.
-/

noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory CategoricalGroup.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option synthInstance.maxSize 4096
universe u r t
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {I : Type t} [Category.{r} I]
local notation "S" => products k B
local notation "D" => pentagon k B

/-- The actual equivalences of bimodule categories on a pair of edges. -/
abbrev Change (M N : BrauerPicard k B) :=
  BimoduleCategoryEquivalence B B M.val.carrier N.val.carrier

variable {M N P M' N' P' : BrauerPicard k B}

/-- A multiplication square, retaining the balanced natural isomorphism. -/
abbrev Square (a : Pairing M N P) (b : Pairing M' N' P')
    (e : Change M M') (d : Change N N') (f : Change P P') :=
  BalancedBifunctor.PairChange a.outer b.outer e.functor d.functor f.functor

theorem square_iff (a : Pairing M N P) (b : Pairing M' N' P')
    (e : Change M M') (d : Change N N') (f : Change P P') :
    Nonempty (Square a b e d f) ↔
      ofProduct a ≫ ofEquivalence f = (ofEquivalence e ⊗ₘ ofEquivalence d) ≫ ofProduct b := by
  rw [← isProductMap_iff]
  exact ⟨fun ⟨t⟩ => ⟨t.i,t.linear⟩, fun ⟨i,h⟩ => ⟨⟨i,h⟩⟩⟩

/-- A comparison up to the triangles, with the target diagram specified. -/
structure Comparison (x : DiagramFrame S I) (y : (D).Diagram I) where
  J {i j : I} (f : i ⟶ j) : Change (x.obj f) (y.obj f)
  change {i j l : I} {f : i ⟶ j} {g : j ⟶ l} {h : i ⟶ l} (p : f ≫ g = h) :
    Square (x.comp p) (y.comp p) (J f) (J g) (J h)

namespace Comparison
variable {x : DiagramFrame (products k B) I} {y : (pentagon k B).Diagram I} (z : Comparison x y)

/-- Pull the reassociation on each tetrahedron through the six equivalences. -/
def data : DiagramData S I where
  toDiagramFrame := x
  assoc {_ _ _ _} {_ _ _ _ _ m} p q r s :=
    let ff := (z.J m).toEquivalence.fullyFaithfulFunctor
    let t := y.assoc p q r s
    ⟨(z.change p).pull (z.change r) (z.change q) (z.change s) ff t.val,
      (z.change p).pull_compatible (z.change r) (z.change q) (z.change s) ff t.val t.property⟩

open DiagramData
variable {n : ℕ} (σ : ComposableArrows I n)

/-- On a chain of arrows, the pullback commutes with all associators. -/
def comparison : (diagram (z.data.onChain σ)).chain.Comparison
    (diagram (y.onChain σ)).chain where
  F p := (z.J (σ.map (homOfLE p))).functor.toFunctor
  μ {_ _ _} {p q} X Y := ((z.change (map_comp σ p q)).app X Y).symm
  natural {_ _ _} {p q} _ _ _ _ f g := by
    erw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact ((z.change (map_comp σ p q)).naturality f g).symm
  assoc {_ _ _ _} {p q r} X Y Z := by
    let a := z.change (map_comp σ p q)
    let b := z.change (map_comp σ (p.trans q) r)
    let c := z.change (map_comp σ q r)
    let d := z.change (map_comp σ p (q.trans r))
    let t := y.assoc (map_comp σ p q) (map_comp σ q r)
      (map_comp σ (p.trans q) r) (map_comp σ p (q.trans r))
    let ff := (z.J (σ.map (homOfLE (p.trans (q.trans r))))).toEquivalence.fullyFaithfulFunctor
    let L := a.lhsIso b X Y Z
    let R := c.rhsIso d X Y Z
    let w := a.pull_comm b c d ff t.val X Y Z
    erw [← Category.assoc]
    refine (Iso.inv_comp_eq L).mpr ?_
    erw [← Category.assoc, Iso.eq_comp_inv R]
    exact w

/-- Pullback preserves the full pentagon on every chain. -/
theorem coherent : z.data.Coherent D := by
  intro n σ i j l m o p q r s
  let X := diagram (z.data.onChain σ)
  let Y := diagram (y.onChain σ)
  have : ((z.comparison σ).F (p.trans (q.trans (r.trans s)))).Faithful :=
    inferInstanceAs (z.J (σ.map (homOfLE (p.trans (q.trans (r.trans s)))))).toEquivalence.functor.Faithful
  apply X.defect_eq (p := p) (q := q) (r := r) (s := s)
  intro W A B C
  rw [one_smul]
  symm
  apply ((z.comparison σ).pentagon_iff W A B C).mpr
  have e : Y.defect i j l m o = 1 := y.coherent σ p q r s
  let F := z.comparison σ
  have h := Y.pentagon (p := p) (q := q) (r := r) (s := s)
    ((F.F p).obj W) ((F.F q).obj A) ((F.F r).obj B) ((F.F s).obj C)
  rw [e, one_smul] at h
  exact h.symm

/-- The pulled back diagram is on the prescribed frame. -/
def pull : (D).Diagram I := ⟨z.data,z.coherent⟩

end Comparison
end CatLib.BrauerPicard
