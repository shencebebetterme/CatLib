/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:03:08 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Pair
public import CatLib.FusionCategory.Grading.DisjointInduction
public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion

/-! # Tannakian reduction by the regular algebra and free induction -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
variable {X Y : Witt.Model k} {L : Type u} [Group L] [Fintype L]
attribute [local instance] nonzero

variable (j : LinearBraidedEmbedding k (FDRep k G) X.C) (i : LinearBraidedEmbedding k (FDRep k L) X.C)

open Deequivariantization LocalModules
set_option synthInstance.maxSize 4096

omit [IsAlgClosed k] [CharZero k] in
theorem etale : IsConnectedEtaleAlgebraObject k (algebra j.F).X := by
  let := j.ff.full
  let := j.ff.faithful
  exact functionAlgebra_connectedEtale j.F

def reduce : Witt.Model k := X.condense (algebra j.F).X (etale j)

theorem regular_dim : fusionFPDim k (algebra j.F).X = (Nat.card G : ℝ) := by
  let b : Module.Basis G k (functions k G) := Pi.basisFun k G
  change fusionFPDim k (j.F.obj (functions k G)) = _
  rw [fusionFPDim_map k j.F (fun V W => (Functor.Monoidal.μIso j.F V W).symm)
    (Functor.Monoidal.εIso j.F).symm,fusionFPDim_eq_finrank,Module.finrank_eq_nat_card_basis b]

theorem reduce_dim : fusionGlobalFPDim (C := (reduce j).C) k =
    fusionGlobalFPDim (C := X.C) k / (Nat.card G : ℝ)^2 := by
  rw [← regular_dim j]
  exact LocalModules.globalFPDim k _ (etale j) X.nd

variable {D : Type (u+1)} [CategoryTheory.Category.{u} D] [BraidedFusionCategory k D]
  (p : LinearBraidedEmbedding k D X.C)
  (d : Disjoint (image j) (FusionImage.classes k p.F p.ff))
  (c : FusionImage.classes k p.F p.ff ≤ (image j).centralizer)

include c in
theorem central (V : D) : Centralizes (p.F.obj V) (algebra j.F).X := by
  have h := (property_le_iff ..).mpr c (p.F.obj V)
    ((FusionImage.property k p.F p.ff _).mpr (p.F.obj_mem_essImage _))
  rw [centralizer,centralizerClasses_property] at h
  exact h _ (image_mem j (functionAlgebra k G).X)

def induce : LinearBraidedEmbedding k D (reduce j).C := by
  let := SimpleClass.fintype k X.C
  let A := (algebra j.F).X
  let := (etale j).1.1
  let := LocalModules.braidedFusion k A (etale j)
  let := (LocalModules.braidedFusion k A (etale j)).rigid
  let ff := disjoint_free p (image j) (disjoint_simples d) A
    (image_mem j (functionAlgebra k G).X) (etale j).2
  exact { F := freeOn p.F A (central j p c)
          braided := freeOnBraided p.F A (central j p c)
          additive := freeOnAdditive k p.F A (central j p c)
          linear := freeOnLinear k p.F A (central j p c)
          ff := { preimage := fun f => ff.preimage f.hom
                  map_preimage := fun f => ObjectProperty.hom_ext _ (ff.map_preimage f.hom)
                  preimage_map := fun f => ff.preimage_map f } }

end CatLib.FusionSeries
