/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:09:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveChart
public import CatLib.CategoryTheory.Monoidal.TensorChainLinear

/-! # Pullback of the universal phase to the homogeneous extension problem
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup.NerveFrame.Section

open CategoryTheory MonoidalCategory Limits MonoidalSimplex
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M : Type*} [Category* M] [MonoidalCategory M]
    {P : BrauerPicardFrame k C M}

open Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option maxRecDepth 5200
variable {G : Type u} [Group G] (D : Discrete G ⥤ M) [D.Monoidal]
    (one : P.piece (D.obj (Discrete.mk 1)) = FiniteSemisimpleBimoduleCategory.regular k C)

local notation "a₀" => (by decide : (0 : Fin 5) < 1)
local notation "a₁" => (by decide : (1 : Fin 5) < 2)
local notation "a₂" => (by decide : (2 : Fin 5) < 3)
local notation "a₃" => (by decide : (3 : Fin 5) < 4)

variable (s : P.Section)
local notation "Δ" => BrauerPicard.pentagon k C

/-- Evaluating the nerve cocycle on a homogeneous four-simplex is
evaluation of the native pentagon defect in the four successive degrees. -/
theorem phase_vertices (x : Fin 5 → G) :
    (s.phase Δ ((vertices x).map D))⁻¹ = (s.compatible D one).defect
      ((x 0)⁻¹*x 1) ((x 1)⁻¹*x 2) ((x 2)⁻¹*x 3) ((x 3)⁻¹*x 4) := by
  let A := s.diagram ((vertices x).map D)
  apply inv_eq_iff_eq_inv.mpr
  apply A.defect_eq (p := le_of_lt a₀) (q := le_of_lt a₁)
    (r := le_of_lt a₂) (s := le_of_lt a₃)
  intro W X Y Z
  let Q := P.multiplication D one
  let j := s.barComparison D one x
  let g := (x 0)⁻¹*x 4
  let u := (show (0 : Fin 5) ≤ 4 by decide)
  let y := s.barChain D x
  let L := TensorChain.constant (Fin 5) (Q.comparisons (s.reassociation D one)).reassociation
  let : (j.F u).Faithful := (inferInstance : (Q.tag g).Faithful)
  let : Preadditive (y.Obj u) := (inferInstance : (Preadditive (Q.piece g).carrier))
  let : Preadditive (L.Obj u) := (inferInstance : (Preadditive Q.Homogeneous))
  let : Linear k (y.Obj u) := (inferInstance : (Linear k (Q.piece g).carrier))
  let : Linear k (L.Obj u) := (inferInstance : (Linear k Q.Homogeneous))
  let : (j.F u).Linear k := (inferInstance : ((Q.tag g).Linear k))
  let z := (s.compatible D one).defect
      ((x 0)⁻¹*x 1) ((x 1)⁻¹*x 2) ((x 2)⁻¹*x 3) ((x 3)⁻¹*x 4)
  have h : A.longPath W X Y Z = z • A.shortPath W X Y Z := by
    refine (j.pentagon_iff_units_smul (p := le_of_lt a₀) (q := le_of_lt a₁)
      (r := le_of_lt a₂) (s := le_of_lt a₃) z W X Y Z).mpr ?_
    exact (s.compatible D one).hasDefect
      ((Q.tag ((x 0)⁻¹*x 1)).obj W) ((Q.tag ((x 1)⁻¹*x 2)).obj X)
      ((Q.tag ((x 2)⁻¹*x 3)).obj Y) ((Q.tag ((x 3)⁻¹*x 4)).obj Z)
  rw [h,inv_smul_smul]

/-- Equality before passing to cohomology. -/
theorem pull_phase :
    pullCochain₄ D (s.phase Δ)⁻¹ = (s.compatible D one).defect := by
  funext a b c d
  rw [pullCochain₄, Pi.inv_apply, bar₄, s.phase_vertices D one]
  simp [-mul_inv_rev]

/-- The fourth obstruction of the restricted multiplication is the
pullback of the class of the section. No finiteness of the group is needed. -/
theorem obstruction₄_eq_pullback (w : (P.multiplication D one).HasReassociation) :
    (P.multiplication D one).obstruction₄ w = fourthPullback D (s.κ₄ Δ)⁻¹ := by
  rw [PicardMultiplication.obstruction₄_eq w (s.compatible D one), κ₄, ← IsCocycle₄.inv_cls, fourthPullback_cls]
  apply (IsFourCocycle.cohomologyClass_eq_iff _ _).mpr
  refine ⟨1, ?_⟩
  intro a b c d
  rw [s.pull_phase D one]
  simp [fourCoboundary]

end CatLib.CategoricalGroup.NerveFrame.Section
