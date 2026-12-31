/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:55:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RealizedRecoupling
public import CatLib.FusionCategory.Frobenius.RibbonTurns

/-! # Ribbon channel matrices for the two inverse double crossings -/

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

include r in
theorem pair (a b : I) :
    ∃ z : I → ℂ, ∀ p : I, ∀ x : Fiber (N.tensor (P.line a) (P.line b)) p,
      component (turn (P.line a) (P.line b)).inv p x = z p • x := by
  choose z h using fun p => inverse_channel r (P.line a) (P.line b) (P.line p)
  refine ⟨z,fun p x => ?_⟩
  have e := h p ((homFromLine p _).symm x)
  have y := congrArg (fun v => component v p (lineOne p)) e
  rw [component_comp,Rules.line_map,component_smul_apply,Rules.line_map] at y
  exact y

include r in
theorem left_turn (a b c d : I) :
    ∃ z : I → ℂ, ∀ x : FusionMultiplicity.Path I M,
      component (s.op (P.line a) (P.line b) (P.line c) first⁻¹).asHom d
        (N.leftPath a b c d x) = z x.1 • N.leftPath a b c d x := by
  obtain ⟨z,h⟩ := pair r a b
  refine ⟨z,fun x => ?_⟩
  rw [fst_inverse]
  change component (N.tensorHom (turn (P.line a) (P.line b)).inv (𝟙 (P.line c))) d _ = _
  erw [leftPath,Rules.tensorHom_pure,h,map_smul]
  rfl

include r in
theorem right_turn (a b c d : I) :
    ∃ z : I → ℂ, ∀ y : FusionMultiplicity.Path I M,
      component (P.line a ◁ (turn (P.line b) (P.line c)).inv) d
        (N.rightPath a b c d y) = z y.1 • N.rightPath a b c d y := by
  obtain ⟨z,h⟩ := pair r b c
  refine ⟨z,fun y => ?_⟩
  change component (N.tensorHom (𝟙 (P.line a)) (turn (P.line b) (P.line c)).inv) d _ = _
  erw [rightPath,Rules.tensorHom_pure,h]
  exact map_smul (N.pure (P.line a) (N.tensor (P.line b) (P.line c)) a y.1 d y.2.2 (lineOne a)) (z y.1) _

include r in
theorem left_rows (a b c d : I) :
    ∃ z : I → ℂ, rows P a b c d (s.op (P.line a) (P.line b) (P.line c) first⁻¹) =
      label M z * rows P a b c d 1 := by
  obtain ⟨z,h⟩ := left_turn r s a b c d
  refine ⟨z,Matrix.ext fun x y => ?_⟩
  rw [rows_apply,h,map_smul,smul_eq_mul,label,Matrix.diagonal_mul,rows_apply,End.one_asHom,
    component_id]

include r in
theorem right_rows (a b c d : I) :
    ∃ z : I → ℂ, rows P a b c d (s.op (P.line a) (P.line b) (P.line c) second⁻¹) =
      forward P.data a b c d * label M z * reverse P.data a b c d := by
  obtain ⟨z,h⟩ := right_turn r a b c d
  refine ⟨z,Matrix.ext fun x y => ?_⟩
  rw [rows_apply,snd_inverse,component_comp,on_left,Matrix.mul_apply]
  simp only [map_sum,map_smul,smul_eq_mul,label,Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  erw [component_comp,h,map_smul,map_smul,smul_eq_mul,reverse_entry,mul_assoc]
  rfl

omit [Fintype I] [Fintype M] in
theorem label_sub (z : I → ℂ) : label M (fun i => z i - 1) = label M z - 1 := by
  ext i j
  simp only [label,Matrix.diagonal_apply,Matrix.sub_apply,Matrix.one_apply]
  split <;> simp

include r in
theorem channel_form : Channels P (action s) := by
  constructor
  · intro a b c d
    obtain ⟨z,h⟩ := left_rows r s a b c d
    refine ⟨fun i => z i - 1,?_⟩
    change padded P a b c d _ = _
    rw [padded,h,rows_one,label_sub,sub_mul,one_mul,add_sub_assoc]
  intro a b c d
  obtain ⟨z,h⟩ := right_rows r s a b c d
  refine ⟨fun i => z i - 1,?_⟩
  change padded P a b c d _ = _
  rw [padded,h,rows_one,label_sub,mul_sub,mul_one,sub_mul,add_sub_assoc]

end Tree


end CatLib.Frobenius.Growth
