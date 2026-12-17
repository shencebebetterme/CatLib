/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:31:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReassociationFunctor
public import CatLib.TensorCategory.Extension.PentagonLoop
public import CatLib.TensorCategory.Extension.FourthObstruction

/-! # Scalar pentagons under a tensor comparison

A comparison `μ(X,Y) : F(X) ⊗ F(Y) ≅ F(X ⊗ Y)` intertwines the two
pentagon paths separately. If `F` is faithful and linear, it reflects any
scalar relation between these paths. A degree-preserving comparison thus
identifies the actual defects `ω` and their classes `O₄ ∈ H⁴(G,kˣ)`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8 on the scalar obstruction to the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.Comparison
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u

variable {C H : Type*} [Category* C] [Category* H]
    {A : TensorReassociation C} {D : TensorReassociation H} {F : C ⥤ H}
    (p : A.Comparison D F)

/-- The iterated tensorator from the left-associated word of length four
in the images to the image of the left-associated word. -/
def sourceFour (W X Y Z : C) :
    D.tensor (D.tensor (D.tensor (F.obj W) (F.obj X)) (F.obj Y)) (F.obj Z) ⟶
      F.obj (A.tensor (A.tensor (A.tensor W X) Y) Z) :=
  D.right (D.right (p.μ W X).hom (F.obj Y)) (F.obj Z) ≫
    D.right (p.μ (A.tensor W X) Y).hom (F.obj Z) ≫ (p.μ (A.tensor (A.tensor W X) Y) Z).hom

/-- The iterated tensorator at the right-associated endpoint of the pentagon. -/
def targetFour (W X Y Z : C) :
    D.tensor (F.obj W) (D.tensor (F.obj X) (D.tensor (F.obj Y) (F.obj Z))) ⟶
      F.obj (A.tensor W (A.tensor X (A.tensor Y Z))) :=
  D.left (F.obj W) (D.left (F.obj X) (p.μ Y Z).hom) ≫
    D.left (F.obj W) (p.μ X (A.tensor Y Z)).hom ≫ (p.μ W (A.tensor X (A.tensor Y Z))).hom

instance (W X Y Z : C) : IsIso (p.sourceFour W X Y Z) := by
  unfold sourceFour
  infer_instance

instance (W X Y Z : C) : IsIso (p.targetFour W X Y Z) := by
  unfold targetFour
  infer_instance

/-- The three edges of the long path are preserved before imposing any pentagon. -/
@[reassoc] theorem longPath_square (W X Y Z : C) :
    p.sourceFour W X Y Z ≫ F.map (A.longPath W X Y Z) =
      D.longPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) ≫ p.targetFour W X Y Z := by
  have r := congrArg (fun f => D.right f (F.obj Z)) (p.assoc W X Y)
  have l := congrArg (D.left (F.obj W)) (p.assoc X Y Z)
  simp only [D.right_comp, D.left_comp] at r l
  simp only [sourceFour, targetFour, longPath, F.map_comp, Category.assoc]
  rw [← p.natural_right_assoc, reassoc_of% r, p.assoc_assoc, D.naturality_middle_assoc,
    ← p.natural_left, reassoc_of% l]

/-- The same pair of tensorators intertwines the two edges of the short path. -/
@[reassoc] theorem shortPath_square (W X Y Z : C) :
    p.sourceFour W X Y Z ≫ F.map (A.shortPath W X Y Z) =
      D.shortPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) ≫ p.targetFour W X Y Z := by
  simp only [sourceFour, targetFour, shortPath, F.map_comp, Category.assoc]
  rw [p.assoc_assoc, D.naturality_first_assoc, ← D.exchange_assoc, p.assoc,
    D.naturality_last_assoc]

variable [Preadditive C] [Preadditive H]

section Scalar
variable {R : Type*} [Semiring R] [Linear R C] [Linear R H] [F.Linear R]
include p

/-- The comparison identifies the scalar pentagon in the target with
the image of the scalar pentagon in the source. The scalar can be zero. -/
theorem map_scalar_pentagon_iff (W X Y Z : C) (s : R) :
    F.map (A.longPath W X Y Z) = F.map (s • A.shortPath W X Y Z) ↔
      D.longPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) =
        s • D.shortPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) := by
  rw [← cancel_epi (p.sourceFour W X Y Z), F.map_smul, Linear.comp_smul,
    p.longPath_square, p.shortPath_square, ← Linear.smul_comp, cancel_mono]

/-- Faithful linear comparisons preserve and reflect scalar pentagons. -/
theorem scalar_pentagon_iff [F.Faithful] (W X Y Z : C) (s : R) :
    A.longPath W X Y Z = s • A.shortPath W X Y Z ↔
      D.longPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) =
        s • D.shortPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) :=
  (show A.longPath W X Y Z = s • A.shortPath W X Y Z ↔
    F.map (A.longPath W X Y Z) = F.map (s • A.shortPath W X Y Z) from
      ⟨congrArg F.map, fun h => F.map_injective h⟩).trans (p.map_scalar_pentagon_iff W X Y Z s)

/-- Reflect the pentagon with an invertible scalar `s : Rˣ`. -/
theorem scalar_pentagon [F.Faithful] (W X Y Z : C) (s : Rˣ)
    (h : D.longPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) =
      s • D.shortPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z)) :
    A.longPath W X Y Z = s • A.shortPath W X Y Z :=
  (p.scalar_pentagon_iff W X Y Z s.val).mpr h

end Scalar

section Graded
variable {k G : Type*} [Field k] [Group G] [Linear k C] [Linear k H]
    [F.Linear k] [F.Faithful] {S : A.GradedStructure k G} {T : D.GradedStructure k G}
    (grade : ∀ X, T.grade (F.obj X) = S.grade X) {ω η : G → G → G → G → kˣ}
include p grade

/-- Pull back the entire scalar pentagon equation along `F`, without
requiring essential surjectivity on any of the graded pieces. -/
theorem hasDefect (hD : T.HasDefect ω) : S.HasDefect ω := by
  intro W X Y Z
  apply p.scalar_pentagon W X Y Z
  simpa only [grade, longPath, shortPath] using hD.eq (F.obj W) (F.obj X) (F.obj Y) (F.obj Z)

/-- Grading faithfulness detects the common scalar in each quadruple of degrees. -/
theorem defect_eq (hA : S.HasDefect ω) (hD : T.HasDefect η) : ω = η :=
  hA.unique (p.hasDefect grade hD)

end Graded

include p in
/-- A degree-preserving faithful linear tensor comparison identifies the
fourth obstructions, even when the defects are chosen independently. -/
theorem obstruction₄_eq {k G : Type u} [Field k] [Group G] [Linear k C] [Linear k H]
    [F.Linear k] [F.Faithful] {S : A.GradedStructure k G} {T : D.GradedStructure k G}
    (grade : ∀ X, T.grade (F.obj X) = S.grade X) {ω η : G → G → G → G → kˣ}
    (hA : S.HasDefect ω) (hD : T.HasDefect η) : hA.obstruction₄ = hD.obstruction₄ := by
  obtain rfl := p.defect_eq grade hA hD
  rfl

end CatLib.TensorReassociation.Comparison
