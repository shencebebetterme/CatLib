/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:33:43 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Flip
public import CatLib.TensorCategory.ExactSequence.Induced

/-! # Commutativity of the induced Hopf algebra over arbitrary fields -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u

namespace MatrixCoefficient
open scoped TensorProduct
open Functor.LaxMonoidal

variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [HasCoend (bifunctor F)]

theorem mul_comm_of_flip (h : Tannaka.LiftsFlip F) (x y : Coend F) : x * y = y * x := by
  induction x using coeff_induction F with
  | zero => simp
  | add _ _ a b => rw [add_mul,mul_add,a,b]
  | pure X φ x =>
    induction y using coeff_induction F with
    | zero => simp
    | add _ _ a b => rw [add_mul,mul_add,a,b]
    | pure Y ψ y =>
      obtain ⟨f,t⟩ := h X Y
      have e (a : F.obj X) (b : F.obj Y) :
          (F.map f).hom (tensorVector F X Y a b) = tensorVector F Y X b a :=
        ConcreteCategory.congr_hom t (a ⊗ₜ[k] b)
      have p : (F.map f).hom.dualMap (tensorForm F Y X ψ φ) = tensorForm F X Y φ ψ := by
        apply tensorVector_ext F X Y
        intro a b
        change tensorForm F Y X ψ φ ((F.map f).hom (tensorVector F X Y a b)) = _
        rw [e,tensorVector_apply,tensorForm_apply,tensorForm_apply,mul_comm]
      rw [coeff_mul_coeff,coeff_mul_coeff,← p,relation]
      exact congrArg (coeff F _ _) (e x y)

end MatrixCoefficient

namespace TensorExactSequence
open MatrixCoefficient RelativeCenter
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

include a in
theorem induced_comm (h : Central k b) (x y : (s.induced k).val) : x * y = y * x := by
  let W := fiber k (i := i) (F := F)
  let : W.Monoidal := s.fiberMonoidal k
  let : HasCoend (bifunctor W) := (s.kernelPair k).toRingFiberPair.coendExists
  exact mul_comm_of_flip W (s.lifts_flip k a ((central_iff k a b s.normal).mp h)) x y

end TensorExactSequence
end CatLib