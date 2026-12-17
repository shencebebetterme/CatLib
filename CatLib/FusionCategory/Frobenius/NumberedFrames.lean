/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:23:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InverseCoordinates
public import CatLib.FusionCategory.Frobenius.WordExpression

/-! # Entries of operation tensors in numbered frames -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple Filter FusionCenter
attribute [local instance] RigidForm.rigid

variable {J : Type} (B : J → BraidedCategory P.Space)
variable {d : FusionTree I × FusionTree I → ℕ} (base : Lattice k P.line d)

abbrev numbers : Numbering d (Active N) :=
  numbering (k := k) (L := P.line) (d := d) (v := Active N) (labels P).1 base (reference P)

abbrev moved (b : Bases N k) := base.move (frameChange P base b)

omit [IsAlgClosed k] in
theorem change_transition {V T : Type*} [AddCommGroup V] [Module k V]
    [Fintype T] [DecidableEq T] (a b : Basis T k V) :
    change a (transition b a) = b := by
  apply DFunLike.ext
  intro i
  apply a.ext_elem
  intro j
  exact congrArg (fun g => g.inv j i) (transition_change a (transition b a))

variable (x y z t : FusionTree I)

theorem moved_eq (b : Bases N k) :
    moved P base b x y =
      ((wordFrame P b x).basis k (labels P).1 (wordFrame P b y)).reindex (numbers P base x y) :=
  change_transition (base x y) _

theorem moved_apply (b : Bases N k) (i : Fin (d (x,y))) :
    moved P base b x y i =
      (wordFrame P b x).unitMap k (wordFrame P b y) ((numbers P base x y).symm i) := by
  rw [moved_eq,Basis.reindex_apply,basis_apply]

theorem moved_expression (i : Fin (d (x,y))) :
    WordExpression P B x y (fun b => moved P base b x y i) :=
  (WordExpression.unit P B x y _).congr fun b _ => (moved_apply P base x y b i).symm

theorem repr_expression {f : Bases N k → (x.obj P.line ⟶ y.obj P.line)}
    (h : WordExpression P B x y f) (i : Fin (d (x,y))) :
    Structural P B (fun b => (moved P base b x y).repr (f b) i) := by
  refine (h.coord ((numbers P base x y).symm i)).congr ?_
  intro b _
  rw [moved_eq,Basis.repr_reindex_apply,TreeFrame.repr]

theorem comp_entry (i : Fin (d (x,y))) (j : Fin (d (y,z))) (l : Fin (d (x,z))) :
    Structural P B (fun b => (moved P base b x z).repr
      (moved P base b x y i ≫ moved P base b y z j) l) :=
  repr_expression P B base x z
    ((moved_expression P B base x y i).comp (moved_expression P B base y z j)) l

theorem tensor_entry (i : Fin (d (x,y))) (j : Fin (d (z,t)))
    (l : Fin (d (node x z,node y t))) :
    Structural P B (fun b => (moved P base b (node x z) (node y t)).repr
      (moved P base b x y i ⊗ₘ moved P base b z t j) l) :=
  repr_expression P B base (node x z) (node y t)
    ((moved_expression P B base x y i).tensor (moved_expression P B base z t j)) l

variable (p : PivotalStructure P.Space) (i : Fin (d (x,y))) (j : Fin (d (y,x)))

theorem trace_entry :
    Structural P B (fun b => comparisonTrace k p.iso (x.obj P.line)
      (moved P base b x y i ≫ moved P base b y x j)) := by
  refine (Structural.const (comparisonTrace k p.iso (x.obj P.line)
    (moved P base (slotBasis N k) x y i ≫ moved P base (slotBasis N k) y x j))).congr ?_
  intro b _
  simp only [moved_apply]
  exact TreeFrame.trace_same (k := k) (L := P.line) p (labels P).1
    (wordFrame P (slotBasis N k) x) (wordFrame P (slotBasis N k) y)
    (wordFrame P b x) (wordFrame P b y)
    ((numbers P base x y).symm i) ((numbers P base y x).symm j)

theorem inverse_expression (δ : k) :
    Structural P B (fun b => ((moved P base b x y).tensorProduct (moved P base b y x)).repr
      (δ • inversePairing p (base x y)) (i,j)) := by
  let l := moved P base (slotBasis N k)
  refine (Structural.const (((l x y).tensorProduct (l y x)).repr
    (δ • inversePairing p (base x y)) (i,j))).congr ?_
  intro b _
  simp only [l,moved_eq]
  exact TreeFrame.inverse_same (k := k) (L := P.line) p (base x y) (labels P).1
    (wordFrame P (slotBasis N k) x) (wordFrame P (slotBasis N k) y) (numbers P base x y)
    (numbers P base y x) (wordFrame P b x) (wordFrame P b y) δ i j

end CatLib.Frobenius.BraidCoordinates
