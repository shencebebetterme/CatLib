/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:06:21 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Canonical
public import CatLib.FusionCategory.FiniteDepth.Dimension

/-! # Jones index as the Frobenius–Perron dimension in the even part -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

open MonoidalCategory FiniteDepth
variable {P} {B : Basis P} {I : Type}

/-- Finite depth in the bimodule presentation. The finitely many simple
summands of the tensor powers admit finite projective realizations
by self-adjoint projections on free left N-modules. -/
structure Depth (B : Basis P) (I : Type) extends System ℂ I B.canonical where
  frame (i : I) : Frame (obj i).V
  projection (i : I) : (frame i).Orthogonal

namespace Depth
variable (D : Depth B I)

def weight (i : I) := Frame.dim P (D.frame i)

theorem positive (i : I) : 0 < D.weight i := by
  apply Frame.Orthogonal.positive _ _ (D.projection i)
  intro h
  have z : 𝟙 (D.obj i) = 0 := CentralBimodule.hom_ext h
  have t : (1 : End (D.obj i)) = 0 := End.ext z
  exact one_ne_zero ((D.scalar i).1 (by rw [map_one,map_zero,t]))

theorem scales : D.toSystem.Scales D.weight B.index := by
  intro i n a p q total split
  let U := CentralBimodule.forget ℂ N
  let e : U.obj (B.canonical ⊗ D.obj i) ≅ P.action.obj (D.obj i).V := B.actionIso (D.obj i)
  let f (j) := e.inv ≫ U.map (p j)
  let g (j) := U.map (q j) ≫ e.hom
  have h : ∑ j, f j ≫ g j = 𝟙 _ := by
    simp only [f,g,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (U.map _) (U.map _) e.hom,← Preadditive.sum_comp,
      ← U.map_comp,← U.map_sum,total,U.map_id,Category.id_comp,Iso.inv_hom_id]
  have s (j) : g j ≫ f j = 𝟙 _ := by
    simp only [f,g,Category.assoc,Iso.hom_inv_id_assoc,← U.map_comp,split,U.map_id]
  let E := Frame.combine (fun j => D.frame (a j)) f g h
  exact (B.scaling (D.frame i) E).symm.trans
    (Frame.sum_dim P E (fun j => D.frame (a j)) f g h s)

variable [Finite I]

@[instance_reducible] def evenPart : FusionCategory ℂ (Envelope B.canonical) :=
  D.toSystem.fusion P.unit_scalar

include D in
theorem index :
    letI := D.toSystem.schur.abelian
    letI := D.toSystem.rigid
    letI := D.evenPart
    fusionFPDim ℂ (tensorGenerator B.canonical) = B.index :=
  D.toSystem.dimension P.unit_scalar D.positive D.scales

end Depth

end CatLib.Subfactor
