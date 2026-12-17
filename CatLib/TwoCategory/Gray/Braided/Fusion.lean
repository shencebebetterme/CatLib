/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:25:02 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.LoopUnit
public import CatLib.TwoCategory.Strong
public import CatLib.TensorCategory.Braided.SymmetricFusion
public import CatLib.Modular.MugerCriterion
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Braided fusion 2-categories and nondegeneracy of loops

The braiding on the loop category comes from interchange. Once that
braiding is symmetric, ordinary Müger nondegeneracy is equivalent to
the rank-one condition on loops. This tests the loop category only.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe t
variable {B : Type*} [Bicategory B] [Strict B]
  (k : Type t) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- A fusion Gray monoid with a chosen braiding. -/
structure BraidedFusion (G : MonoidStructure B) where
  fusion : IsFusion k G
  braid : Braiding G

variable {k} {G : MonoidStructure B} [IsAlgClosed k]

/-- Keep the original horizontal tensor and the interchange braiding. -/
@[instance_reducible] def IsFusion.braidedLoops (h : IsFusion k G) :
    BraidedFusionCategory k (EndMonoidal G.unit) := by
  letI := h.finite
  letI := endRigid G.unit
  letI := G.braided
  letI := h.omega.1
  letI := FusionCategory.ofExisting k (EndMonoidal G.unit)
  exact BraidedFusionCategory.ofExisting k _

/-- With symmetric interchange, the only way the loops can have
trivial Müger center is for all simples to be identity loops. -/
theorem IsFusion.omega_muger_iff_of_symmetry (h : IsFusion k G)
    (symm : ∀ X Y : EndMonoidal G.unit,
      (G.unitTensor.crossing X Y).hom ≫ (G.unitTensor.crossing Y X).hom = 𝟙 (X ≫ Y)) :
    letI := G.braided
    IsMugerNondegenerate (EndMonoidal G.unit) ↔ IsStronglyFusion k G := by
  let := h.finite
  let := endRigid G.unit
  let := h.omega.1
  let := h.braidedLoops
  rw [isMugerNondegenerate_iff k, h.stronglyFusion_iff_subsingleton]
  constructor
  · intro nd
    have all (i : SimpleClass (EndMonoidal G.unit)) : i = fusionUnitClass k :=
      nd i fun j => symm i.rep j.rep
    exact ⟨fun i j => (all i).trans (all j).symm⟩
  · exact fun h i _ => h.elim _ _

/-- In characteristic zero the ordinary modularity test for loops
with symmetric interchange reduces to the rank of the loop category. -/
theorem IsFusion.omega_modular_iff_of_symmetry [CharZero k] (h : IsFusion k G)
    (symm : ∀ X Y : EndMonoidal G.unit,
      (G.unitTensor.crossing X Y).hom ≫ (G.unitTensor.crossing Y X).hom = 𝟙 (X ≫ Y)) :
    letI := h.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := h.braidedLoops
    ∀ r : RibbonStructure (EndMonoidal G.unit), r.IsModular k ↔
      Nat.card (SimpleClass (EndMonoidal G.unit)) = 1 := by
  let := h.finite
  let := endRigid G.unit
  let := G.braided
  let := h.braidedLoops
  intro r
  exact (r.isModular_iff_isMugerNondegenerate_over k).trans
    ((h.omega_muger_iff_of_symmetry symm).trans h.stronglyFusion_iff_rank_one)

open FusionCenter

/-- A nonzero unit entry pins down the exact rank of a symmetric
fusion category's S-matrix, even in positive characteristic. -/
theorem rank_sMatrix_of_centralizes {D : Type*} [Category* D] [BraidedFusionCategory k D]
    [Fintype (SimpleClass D)] (r : RibbonStructure D) (h : ∀ X Y : D, Centralizes X Y) :
    (r.sMatrix k).rank = 1 := by
  let d : SimpleClass D → k := fun i => pivotalDimension k r.toBraidingTwist.toPivotal i.rep
  have mat : r.sMatrix k = Matrix.vecMulVec d d := by
    ext i j
    exact r.sMatrix_of_centralizes k i j (h _ _)
  let u : SimpleClass D := fusionUnitClass k
  have du : d u = 1 := by
    refine Eq.trans ?_ (pivotalDimension_unit_over k r.toBraidingTwist.toPivotal)
    exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := D)).symm
      (pivotalDimension_iso r.toBraidingTwist.toPivotal (fusionUnitClassRepIso k))
  rw [mat]
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  have lower := (Matrix.vecMulVec d d).rank_submatrix_le (fun _ : Unit => u) (fun _ : Unit => u)
  have minor : (Matrix.vecMulVec d d).submatrix (fun _ : Unit => u) (fun _ : Unit => u) = 1 := by
    ext i j
    cases i
    cases j
    simp [Matrix.vecMulVec_apply, du]
  simpa only [minor, Matrix.rank_one, Fintype.card_unit] using lower

namespace BraidedFusion
variable (C : BraidedFusion k G)

/-- Loops form a symmetric fusion category with their original
Eckmann–Hilton braiding. The symmetric structure is derived from
the higher braiding, with no rank or strong fusion assumption. -/
@[instance_reducible] def omega : SymmetricFusionCategory k (EndMonoidal G.unit) where
  toBraidedFusionCategory := C.fusion.braidedLoops
  symmetry := C.braid.loop_symmetry_of_braiding

include C in
/-- Ordinary Müger nondegeneracy of loops detects bosonic strong fusion. -/
theorem omega_muger_iff :
    letI := G.braided
    IsMugerNondegenerate (EndMonoidal G.unit) ↔ IsStronglyFusion k G :=
  C.fusion.omega_muger_iff_of_symmetry C.braid.loop_symmetry_of_braiding

/-- An ordinary modular loop category must have rank one. -/
theorem omega_modular_iff_rank_one [CharZero k] :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := C.fusion.braidedLoops
    ∀ r : RibbonStructure (EndMonoidal G.unit), r.IsModular k ↔
      Nat.card (SimpleClass (EndMonoidal G.unit)) = 1 :=
  C.fusion.omega_modular_iff_of_symmetry C.braid.loop_symmetry_of_braiding

/-- Equivalently the loops are linearly braided equivalent to vector spaces. -/
theorem omega_modular_iff_vec [CharZero k] :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := C.fusion.braidedLoops
    ∀ r : RibbonStructure (EndMonoidal G.unit), r.IsModular k ↔
      Nonempty (LinearBraidedEquivalence k (EndMonoidal G.unit) (FGModuleCat.{t} k)) := by
  let := C.fusion.finite
  let := endRigid G.unit
  let := G.braided
  let := C.fusion.braidedLoops
  intro r
  exact (C.omega_modular_iff_rank_one r).trans
    (C.fusion.stronglyFusion_iff_rank_one.symm.trans C.fusion.stronglyFusion_iff_omega_vec)

set_option maxHeartbeats 900000 in
/-- Every ribbon S-matrix of loops has rank one, regardless of
the number of simple loops. -/
theorem omega_sMatrix_rank [Fintype (SimpleClass (EndMonoidal G.unit))] :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := C.fusion.braidedLoops
    ∀ r : RibbonStructure (EndMonoidal G.unit), (r.sMatrix k).rank = 1 := by
  let := C.fusion.finite
  let := endRigid G.unit
  let := G.braided
  let := C.fusion.braidedLoops
  intro r
  apply rank_sMatrix_of_centralizes (k := k) (D := EndMonoidal G.unit) r
  exact fun i j => C.braid.loop_symmetry_of_braiding i j

/-- The identity twist on loops is ribbon. -/
def canonicalRibbon :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := G.braided
    RibbonStructure (EndMonoidal G.unit) := by
  letI := C.fusion.finite
  letI := endRigid G.unit
  letI := C.braid.symmetricLoopsOfBraiding
  exact symmetricRibbon _

/-- The criterion applies in particular to the canonical ribbon structure. -/
theorem canonical_modular_iff [CharZero k] :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := C.fusion.braidedLoops
    C.canonicalRibbon.IsModular k ↔ IsStronglyFusion k G :=
  (C.omega_modular_iff_rank_one C.canonicalRibbon).trans C.fusion.stronglyFusion_iff_rank_one.symm

end BraidedFusion

/-- A nondegenerate loop category with more than one simple class
obstructs *any* braiding on the ambient fusion Gray monoid. -/
theorem IsFusion.no_braiding_of_nondegenerate_loops (h : IsFusion k G)
    (nd : letI := G.braided; IsMugerNondegenerate (EndMonoidal G.unit))
    (many : 1 < Nat.card (SimpleClass (EndMonoidal G.unit))) : IsEmpty (Braiding G) := by
  refine ⟨fun b => ?_⟩
  let D : BraidedFusion k G := ⟨h,b⟩
  exact (ne_of_gt many) (h.stronglyFusion_iff_rank_one.mp (D.omega_muger_iff.mp nd))

end CatLib.TwoCategory.Gray
