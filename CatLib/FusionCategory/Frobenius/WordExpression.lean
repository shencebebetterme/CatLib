/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:18:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StructuralVector
public import CatLib.FusionCategory.Frobenius.TreeConjugation

/-! # Closure of structural word formulas under categorical operations -/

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

def WordExpression (x y : FusionTree I) (f : Bases N k → (x.obj P.line ⟶ y.obj P.line)) :=
  Expansion P B (fun b => carry P b x y (f b))

namespace WordExpression
variable {P B} {x y z t : FusionTree I} {f g : Bases N k → (x.obj P.line ⟶ y.obj P.line)}

theorem coord (h : WordExpression P B x y f)
    (i : Pairs (x.slots (Active N)) (y.slots (Active N))) :
    Structural P B (fun b => (wordFrame P b x).coord k (wordFrame P b y) i (f b)) := by
  refine (Expansion.apply h ((wordFrame P (slotBasis N k) x).coord k
    (wordFrame P (slotBasis N k) y) i)).congr ?_
  exact fun b hb => (coord_tree P b hb x y i (f b)).symm

omit [IsAlgClosed k] in
theorem congr (h : WordExpression P B x y f) (e : ∀ b, Normalized b → f b = g b) :
    WordExpression P B x y g :=
  Expansion.congr h fun b hb => congrArg (carry P b x y) (e b hb)

omit [IsAlgClosed k] in
theorem comp {g : Bases N k → (y.obj P.line ⟶ z.obj P.line)}
    (h : WordExpression P B x y f) (hg : WordExpression P B y z g) :
    WordExpression P B x z (fun b => f b ≫ g b) := by
  refine (Expansion.bilinear h hg (Linear.comp (S := k) (x.obj P.line)
    (y.obj P.line) (z.obj P.line))).congr ?_
  exact fun b _ => (carry_comp P b x y z (f b) (g b)).symm

omit [IsAlgClosed k] in
theorem tensor {g : Bases N k → (z.obj P.line ⟶ t.obj P.line)}
    (h : WordExpression P B x y f) (hg : WordExpression P B z t g) :
    WordExpression P B (node x z) (node y t) (fun b => f b ⊗ₘ g b) := by
  refine (Expansion.bilinear h hg (tensorHomLinear₂ k (x.obj P.line) (y.obj P.line)
    (z.obj P.line) (t.obj P.line))).congr ?_
  exact fun b _ => (carry_tensor P b x y z t (f b) (g b)).symm

omit [IsAlgClosed k] in
theorem smul {a : Bases N k → k} (h : WordExpression P B x y f) (ha : Structural P B a) :
    WordExpression P B x y (fun b => a b • f b) :=
  (Expansion.smul ha h).congr fun b _ => (carry_smul P b x y (a b) (f b)).symm

omit [IsAlgClosed k] in
theorem sum {T : Type} [Fintype T] {f : T → Bases N k → (x.obj P.line ⟶ y.obj P.line)}
    (h : ∀ i, WordExpression P B x y (f i)) :
    WordExpression P B x y (fun b => ∑ i, f i b) := by
  refine (Expansion.sum (f := fun i b => carry P b x y (f i b)) Finset.univ
    (fun i _ => h i)).congr ?_
  exact fun b _ => (carry_sum P b x y (fun i => f i b)).symm

variable (P B)
omit [IsAlgClosed k] in
theorem identity (x : FusionTree I) : WordExpression P B x x (fun _ => 𝟙 _) :=
  (Expansion.fixed (𝟙 (x.obj P.line))).congr fun b _ => (carry_id P b x).symm

theorem column (x : FusionTree I) (i : I) (j : x.slots (Active N) i) :
    WordExpression P B (leaf i) x (fun b => (wordFrame P b x).col i j) :=
  (Expansion.fixed _).congr fun b hb => (carry_col P b hb x i j).symm

theorem row (x : FusionTree I) (i : I) (j : x.slots (Active N) i) :
    WordExpression P B x (leaf i) (fun b => (wordFrame P b x).row i j) :=
  (Expansion.fixed _).congr fun b hb => (carry_row P b hb x i j).symm

theorem unit (x y : FusionTree I) (i : Pairs (x.slots (Active N)) (y.slots (Active N))) :
    WordExpression P B x y
      (fun b => (wordFrame P b x).unitMap k (wordFrame P b y) i) :=
  (Expansion.fixed _).congr fun b hb => (carry_unit P b hb x y i).symm

theorem of_coordinates (h : ∀ i,
    Structural P B (fun b => (wordFrame P b x).coord k (wordFrame P b y) i (f b))) :
    WordExpression P B x y f := by
  refine (sum (fun i => (unit P B x y i).smul (h i))).congr ?_
  exact fun b _ => reconstruct k (labels P).1 (wordFrame P b x) (wordFrame P b y) (f b)

end WordExpression
end CatLib.Frobenius.BraidCoordinates
