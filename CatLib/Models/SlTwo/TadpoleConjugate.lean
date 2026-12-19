/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:05:40 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleRecognition
public import CatLib.FusionCategory.Dimension.GaloisConjugate

/-! # Galois transport of the ribbon recognition criterion -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 1500000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [BraidedFusionCategory k C]
open FusionCenter
variable {D : Type*} [Category.{0} D] [FusionCategory k D] [BraidedCategory D]
    (S : RibbonStructure D) (σ : k ≃+* k)
set_option backward.isDefEq.respectTransparency false

omit [IsAlgClosed k] in
theorem conjugate_dim (i : SimpleClass D) :
    let a := ribbonSimpleDimensionOver k S i
    letI := FusionCategory.conjugate (C := D) σ
    ribbonSimpleDimensionOver k S i = σ a := by
  have u := conjugate_unit_scalar (C := D) σ (S.trace (𝟙 i.rep))
  have w := ribbonTrace_id_eq_ribbonSimpleDimensionOver k S i
  let := FusionCategory.conjugate (C := D) σ
  exact (ribbonTrace_id_eq_ribbonSimpleDimensionOver k S i).symm.trans (u.trans (congrArg σ w))

theorem conjugate_twist (i : SimpleClass D) :
    let a := twistScalar k S i
    letI := FusionCategory.conjugate (C := D) σ
    twistScalar k S i = σ a := by
  let a := twistScalar k S i
  have u : σ.symm (σ a) • 𝟙 i.rep = S.θ.hom.app i.rep := by
    rw [σ.symm_apply_apply]; exact twistScalar_smul_id k S i
  let := FusionCategory.conjugate (C := D) σ
  exact smul_left_injective k (id_nonzero i.rep) ((twistScalar_smul_id k S i).trans u.symm)

variable (A : Alcove k r C) (R : RibbonStructure C) (B : Alcove k r D)

/-- The equivalence is linear after conjugating the scalar action of the
target. The underlying tensor product and twist stay fixed. -/
def ConjugateRibbon : Prop :=
  let V := B.label
  letI := FusionCategory.conjugate (C := D) σ
  ∃ E : LinearBraidedEquivalence k C D,
      (∀ i, Nonempty ((V i).rep ≅ E.equiv.functor.obj (A.label i).rep)) ∧
      ∀ Z, E.equiv.functor.map (R.θ.hom.app Z) = S.θ.hom.app (E.equiv.functor.obj Z)

theorem Alcove.conjugate [CharZero k] (h : 0 < r)
    (d : ∀ i, ribbonSimpleDimensionOver k R (A.label i) = σ (ribbonSimpleDimensionOver k S (B.label i)))
    (t : ∀ i, twistScalar k R (A.label i) = σ (twistScalar k S (B.label i))) :
    ConjugateRibbon S σ A R B := by
  have m (i j : J) := conjugate_fusionMultiplicity σ (B.label i).rep (B.label (Fin.last r)).rep (B.label j).rep
  have a (i : J) := (d i).trans (conjugate_dim S σ (B.label i)).symm
  have b (i : J) := (t i).trans (conjugate_twist S σ (B.label i)).symm
  let V := B.label
  have z := B.zero
  have f (i j : J) := (m i j).trans (B.rule i j)
  let := FusionCategory.conjugate (C := D) σ
  let := BraidedFusionCategory.ofExisting k D
  let T : Alcove k r D := ⟨V,z,f⟩
  exact A.ribbon R T S h a b

end CatLib.SlTwo.Tadpole
