/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:49:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Independence of the simple transfer functionals

Evaluation on the isotypic components of the induction end separates the
loop colors. Each diagonal evaluation is the nonzero pivotal dimension of
one simple. This calculation works over any algebraically closed field.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CategoryTheory.Limits
open scoped Classical
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "U" => centralInductionObj (C := C) k (𝟙_ C)

/-- The unit map into the induction end supported on a single simple label. -/
def simpleEndSection (i : SimpleClass C) : 𝟙_ C ⟶ inductionEnd (𝟙_ C) :=
  (inductionEndEquiv k _ _).symm ((natTransSimpleEquiv k _ _).symm
    (fun j => if j = i then (λ_ j.rep).hom ≫ (ρ_ j.rep).inv else 0))

/-- Pairing a transfer functional with a simple end section closes one labelled circle. -/
theorem simpleEndSection_transfer (p : PivotalStructure C) (i j : SimpleClass C) :
    simpleEndSection k i ≫ transfer p j.rep U (endCounit k (𝟙_ C)) =
      if j = i then pivotalDimension k p j.rep • 𝟙 _ else 0 := by
  let s := simpleEndSection k i
  have ev := crossing_endCounit k U.2 (endCrossing_evaluation k (𝟙_ C)) j.rep
  have app : (inductionEndEquiv k _ _ s).app j.rep =
      if j = i then (λ_ j.rep).hom ≫ (ρ_ j.rep).inv else 0 := by
    unfold s simpleEndSection
    rw [Equiv.apply_symm_apply]
    exact congrFun ((natTransSimpleEquiv k _ _).apply_symm_apply _) j
  rw [transfer, ← closeStrand_precomp, ← Category.assoc (U.2.β j.rep).hom,
    ev, ← Category.assoc, ← inductionEndEquiv_app, app]
  split_ifs
  · rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc
      _ = η_ j.rep (j.repᘁ) ≫ pivotalCap p j.rep := by unfold closeStrand; monoidal
      _ = _ := quantumDimension_asHom k (p.iso.hom.app j.rep)
  · simp [closeStrand, monoidalComp]

/-- Transfer functionals of the simple objects are linearly independent on the induced unit. -/
theorem linearIndependent_transferFunctional (p : PivotalStructure C) :
    LinearIndependent k (fun j : SimpleClass C => transfer p j.rep U (endCounit k (𝟙_ C))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a eq i
  have test := congrArg (simpleEndSection k i ≫ ·) eq
  simp only [Preadditive.comp_sum, Linear.comp_smul, simpleEndSection_transfer, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, comp_zero, smul_smul] at test
  let := FusionCategory.simpleUnit (C := C) k
  exact (mul_eq_zero.mp ((smul_eq_zero.mp test).resolve_right (id_nonzero _))).resolve_right
    (simple_quantumDimension_ne_zero k (X := i.rep) (p.iso.app i.rep))

end CatLib.FusionCenter
