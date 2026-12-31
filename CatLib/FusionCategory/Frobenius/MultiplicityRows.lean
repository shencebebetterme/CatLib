/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:01:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularBraidSplitting
public import CatLib.FusionCategory.Frobenius.DenseWordSplitting
public import CatLib.FusionCategory.Frobenius.MixedTwistActions

/-! # From the right regular representation to the mixed multiplicity space -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Tree
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Cable
attribute [local instance] RigidForm.fusion RigidForm.rigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {P : N.RigidForm ℂ}

attribute [local instance] simple_line
open FusionCenter
variable [BraidedCategory P.Space] (r : RibbonStructure P.Space) (s : System P.Space κ)

variable (a b c d : I)
open Regular

/-- Evaluation on row i followed by the path expansion. Invalid slots contribute zero. -/
def rowMap (i : FusionMultiplicity.Path I M) :
    imageAlgebra (action s a b c d) →ₗ[ℂ] (P.line d ⟶ source P a b c) where
  toFun X := (homFromLine d (source P a b c)).symm
    (∑ j, X.val i j • N.leftPath a b c d j)
  map_add' X Y := by
    simp only [Subalgebra.coe_add,Matrix.add_apply,add_smul,Finset.sum_add_distrib,map_add]
  map_smul' t X := by
    simp only [Subalgebra.coe_smul,Matrix.smul_apply,smul_eq_mul,
      mul_smul,← Finset.smul_sum,map_smul,RingHom.id_apply]

theorem row_eval (i : FusionMultiplicity.Path I M) (X : imageAlgebra (action s a b c d)) :
    homFromLine d (source P a b c) (rowMap s a b c d i X) =
      ∑ j, X.val i j • N.leftPath a b c d j :=
  LinearEquiv.apply_symm_apply _ _

theorem row_one (i : FusionMultiplicity.Path I M) :
    homFromLine d (source P a b c) (rowMap s a b c d i 1) =
      N.leftPath a b c d i := by
  rw [row_eval]
  simp [Matrix.one_apply]

theorem row_intertwines (i : FusionMultiplicity.Path I M) (g : FreeGroup (Fin 2))
    (X : imageAlgebra (action s a b c d)) :
    rowMap s a b c d i (rhs (action s a b c d) (External.Companion.incl _ g) X) =
      mixed (P.line a) (P.line b) (P.line c) (P.line d) g (rowMap s a b c d i X) := by
  let T := letters (P.line a) (P.line b) (P.line c) g
  have eq : action s a b c d (External.Companion.incl _ g)⁻¹ = padded P a b c d T := by
    change padded P a b c d (s.op (P.line a) (P.line b) (P.line c) (External.Companion.incl _ g)⁻¹⁻¹) = _
    rw [inv_inv,s.discrete]
  apply (homFromLine d (source P a b c)).injective
  rw [row_eval,right_apply,eq]
  change _ = component T.asHom d (homFromLine d (source P a b c) (rowMap s a b c d i X))
  rw [row_eval]
  simp only [Matrix.mul_apply,Finset.sum_smul,map_sum,map_smul,padded_expand P a b c d T,
    Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

theorem line_splitting (h : RegularSplitting (action s)) :
    (mixed (P.line a) (P.line b) (P.line c) (P.line d)).IsSemisimpleRepresentation := by
  have ss := discrete_split (Regular.right_continuous (action_continuous a b c d s))
    (h a b c d).2
  refine Disk.Slots.by_images (fun _ : FusionMultiplicity.Path I M =>
    imageAlgebra (action s a b c d)) _ (fun _ => (rhs (action s a b c d)).comp (External.Companion.incl _))
    (rowMap s a b c d) (row_intertwines s a b c d) ?_ (fun _ => ss)
  intro v
  let E := homFromLine d (source P a b c)
  refine ⟨fun i => N.readLeft a b c d i (E v) • 1,?_⟩
  apply E.injective
  simp only [E,map_sum,map_smul,row_one]
  exact (N.expandLeft a b c d _).symm

end Tree


end CatLib.Frobenius.Growth
