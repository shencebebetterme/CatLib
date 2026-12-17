/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:19:51 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Resolution
public import CatLib.TwoCategory.StateSum.TenJ.Short

/-! # Cutting the short side in bent coordinates

The inverse of the positive short side in Douglas–Reutter, Figures 13–14,
uses one trace copairing per simple strand, weighted by its dimension.
The trace here is evaluated after bending both faces into composition
channels. Transport of trace pairings across the bends is a separate issue.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (k : Type*) [Field k] [IsAlgClosed k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B] [SimpleObject G.unit] (S : Surface G) (lin : TensorLinear k G)
    {A D : B} [Fintype (SimpleClass (A ⟶ D))]

/-- Cut a 2-cell through simple strands using the surface trace. -/
def strandCut (X Y : A ⟶ D) : (X ⟶ Y) →ₗ[k] Semisimple.SimpleChannels k X Y := by
  let := LocallyFiniteSemisimple.finite (k := k) A D
  let : ∀ i : SimpleClass (A ⟶ D), ((S.trace k lin A D).contraction i.rep Y).IsPerfPair :=
    fun i => S.strandPerfect k lin i.rep Y
  exact (S.trace k lin A D).splitChannels X Y SimpleClass.rep (fun i => S.dim k lin i.rep)

/-- The dimension-weighted cut inverts ordinary composition. -/
theorem strandCut_eq (X Y : A ⟶ D) (u : X ⟶ Y) :
    letI := LocallyFiniteSemisimple.finite (k := k) A D
    strandCut k S lin X Y u =
      (Semisimple.compositionSewEquiv k (fun i => finrank_endomorphism_simple_eq_one k i.rep)
        X Y (LocallyFiniteSemisimple.semisimple (k := k) Y)).symm u := by
  let := LocallyFiniteSemisimple.finite (k := k) A D
  let : ∀ i : SimpleClass (A ⟶ D), ((S.trace k lin A D).contraction i.rep Y).IsPerfPair :=
    fun i => S.strandPerfect k lin i.rep Y
  exact ((S.trace k lin A D).simple_inverse X Y
    (LocallyFiniteSemisimple.semisimple (k := k) Y) (S.radical k lin Y Y) u).symm

variable (s : Simplex G) [Fintype s.ShortLabel]

/-- Bend the boundary, cut with simple-strand dimensions, and undo
the two face bends. This computes the inverse in the original face spaces. -/
theorem Simplex.shortSide_inverse (u : s.start ⟶ s.fourth) :
    (s.shortSide k S.planar).symm u =
      (s.shortFaces k).symm ((bendChannels
        ((leftTensor G s.e02).mapAdjunction (S.planar.dual s.t234).out)
        (S.planar.dual (G.R s.t012 s.e24)).back k s.shortX s.q0124.right).symm
          (strandCut k S lin _ _ ((unbend
            ((leftTensor G (G.obj s.e01 s.e12)).mapAdjunction (S.planar.dual s.t234).out)
            (S.planar.dual (G.R s.t012 s.e24)).back k s.shortX s.q0124.right
            (G.interchanger s.t012 (S.planar.dual s.t234).star).symm).symm (s.shortSpace k u)))) := by
  rw [strandCut_eq]
  rfl

end CatLib.TwoCategory.StateSum.TenJ
