/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:51:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonNeighbourhood
public import CatLib.FusionCategory.Frobenius.CoherentWord
public import CatLib.FusionCategory.Frobenius.SimpleLinePentagon
public import CatLib.FusionCategory.GoodReduction.VacuumNorm

/-! # The completed word action on all multiplicity slots -/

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

abbrev source (P : N.RigidForm ℂ) (a b c : I) := (P.line a ⊗ P.line b) ⊗ P.line c

variable (P) (a b c d : I)
def rows : End (source P a b c) →ₗ[ℂ] Mat I M ℂ where
  toFun T := Matrix.of fun x y =>
    N.readLeft a b c d y (component T.asHom d (N.leftPath a b c d x))
  map_add' _ _ := Matrix.ext fun _ y => map_add (N.readLeft a b c d y) _ _
  map_smul' _ _ := Matrix.ext fun _ y => map_smul (N.readLeft a b c d y) _ _

theorem rows_apply (T : End (source P a b c)) (x y : FusionMultiplicity.Path I M) :
    rows P a b c d T x y =
      N.readLeft a b c d y (component T.asHom d (N.leftPath a b c d x)) := rfl

theorem expand (T : End (source P a b c)) (x : FusionMultiplicity.Path I M) :
    component T.asHom d (N.leftPath a b c d x) =
      ∑ y, rows P a b c d T x y • N.leftPath a b c d y := N.expandLeft _ _ _ _ _

theorem rows_mul (S T : End (source P a b c)) :
    rows P a b c d (S*T) = rows P a b c d T * rows P a b c d S := by
  ext x y
  rw [rows_apply,End.mul_asHom,component_comp,expand P _ _ _ _ T,Matrix.mul_apply]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem rows_one :
    rows P a b c d 1 = forward P.data a b c d * reverse P.data a b c d := by
  ext x y
  rw [rows_apply,End.one_asHom,component_id,readLeft_path,Matrix.mul_apply]
  exact (P.data.rows _ _ _ _ _ _).symm

def padded (T : End (source P a b c)) :=
  1 + rows P a b c d T - rows P a b c d 1

theorem padded_one : padded P a b c d 1 = 1 := by simp [padded]

theorem padded_mul (S T : End (source P a b c)) :
    padded P a b c d (S*T) = padded P a b c d T * padded P a b c d S := by
  simp only [padded,add_mul,sub_mul,mul_add,mul_sub,one_mul,mul_one,← rows_mul]
  abel

theorem padded_expand (T : End (source P a b c)) (x : FusionMultiplicity.Path I M) :
    component T.asHom d (N.leftPath a b c d x) =
      ∑ y, padded P a b c d T x y • N.leftPath a b c d y := by
  have h := expand P a b c d 1 x
  rw [End.one_asHom,component_id] at h
  simp only [padded,Matrix.sub_apply,Matrix.add_apply,sub_smul,add_smul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← h,← expand,Matrix.one_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  abel

variable {P} [BraidedCategory P.Space] (s : System P.Space κ)

def action : Actions I M := fun a b c d => {
  toFun g := padded P a b c d (s.op (P.line a) (P.line b) (P.line c) g⁻¹)
  map_one' := by rw [inv_one,map_one,padded_one]
  map_mul' _ _ := by rw [mul_inv_rev,map_mul,padded_mul] }

theorem action_continuous : PlaceContinuous κ.toRingHom (action s a b c d) :=
  ((PlaceContinuous.const 1).add
    (((s.cont (P.line a) (P.line b) (P.line c)).comp continuous_inv).map (rows P a b c d))).sub
      (.const _)

end Tree


end CatLib.Frobenius.Growth
