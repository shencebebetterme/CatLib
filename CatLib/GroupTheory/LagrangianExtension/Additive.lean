/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:31:32 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Swap

/-! # Additivity of swap cohomology on homomorphisms -/
@[expose] public section
noncomputable section
namespace CatLib.SwapCohomology
open scoped TensorProduct
open TensorProduct
universe u
variable {B D E : Type*} [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]

@[simp] theorem induced_id : induced (AddMonoidHom.id B) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientAddGroup.induction_on with | _ t =>
  suffices h : skewMap (AddMonoidHom.id B) t = t by
    exact congrArg (QuotientAddGroup.mk (s := (boundary B).range)) h
  apply Subtype.ext
  change squareMap (AddMonoidHom.id B) t.val = t.val
  induction t.val using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,hx,hy]

theorem induced_comp (g : D →+ E) (f : B →+ D) (x : H B) :
    induced (g.comp f) x = induced g (induced f x) := by
  induction x using QuotientAddGroup.induction_on with | _ t =>
  suffices h : skewMap (g.comp f) t = skewMap g (skewMap f t) by
    exact congrArg (QuotientAddGroup.mk (s := (boundary E).range)) h
  apply Subtype.ext
  change squareMap (g.comp f) t.val = squareMap g (squareMap f t.val)
  induction t.val using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

def cross (f g : B →+ D) := TensorProduct.map f.toIntLinearMap g.toIntLinearMap

theorem cross_flip (f g : B →+ D) (t : Square B) :
    flip D (cross f g t) = cross g f (flip B t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem expand (f g : B →+ D) (t : Square B) :
    squareMap (f+g) t = squareMap f t + squareMap g t + (cross f g t + cross g f t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [squareMap_tmul,AddMonoidHom.add_apply,add_tmul,tmul_add,cross,map_tmul,
      AddMonoidHom.coe_toIntLinearMap]
    abel
  | add x y hx hy => simp only [map_add,hx,hy]; abel

/-- Example B.1.3. The mixed terms of the square are a coboundary on skew tensors. -/
theorem induced_add (f g : B →+ D) : induced (f+g) = induced f + induced g := by
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientAddGroup.induction_on with | _ t =>
  change QuotientAddGroup.mk (skewMap (f+g) t) =
    (QuotientAddGroup.mk (skewMap f t + skewMap g t) : H D)
  apply QuotientAddGroup.eq.mpr
  refine ⟨-cross f g t.val,Subtype.ext ?_⟩
  change -cross f g t.val - flip D (-cross f g t.val) =
    -squareMap (f+g) t.val + (squareMap f t.val + squareMap g t.val)
  rw [map_neg,cross_flip,show flip B t.val = -t.val from t.property,map_neg,expand]
  abel

def onMaps : (B →+ D) →+ (H B →+ H D) :=
  AddMonoidHom.mk' induced induced_add

end CatLib.SwapCohomology
