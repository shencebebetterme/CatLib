/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:41:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.Comparison

/-! # Extension of operations between tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {R k ι κ : Type*} [CommRing R] [Field k] [Algebra R k]
    {A H B D : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring H] [Algebra k H] [Algebra R H] [IsScalarTower R k H]
    [Ring D] [Algebra k D] [Algebra R D] [IsScalarTower R k D]

variable {ν C Y : Type*} [Ring C] [Algebra R C]
    [Ring Y] [Algebra k Y] [Algebra R Y] [IsScalarTower R k Y]

namespace Comparison

variable (m : Comparison R k ι A H) (p : Comparison R k κ B D)

abbrev Matches (f : A →ₗ[R] B) (F : H →ₗ[k] D) : Prop :=
  ∀ x, p.incl (f x) = F (m.incl x)

def extend (f : A →ₗ[R] B) : H →ₗ[k] D :=
  m.target.constr k fun i => p.incl (f (m.source i))

theorem extend_matches (f : A →ₗ[R] B) : m.Matches p f (m.extend p f) := by
  suffices e : p.incl ∘ₗ f = (m.extend p f).restrictScalars R ∘ₗ m.incl from
    fun x => LinearMap.congr_fun e x
  apply m.source.ext
  intro i
  simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,m.basis_eq,extend,
    Basis.constr_basis]

omit [IsScalarTower R k H] in
theorem spanning {P : H → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : k) x, P x → P (c • x)) (base : ∀ x, P (m.incl x)) (z : H) : P z := by
  have u : z ∈ Submodule.span k (Set.range m.target) := by rw [m.target.span_eq]; trivial
  induction u using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    rw [← m.basis_eq]
    exact base _
  | zero => exact zero
  | add x y _ _ a b => exact add x y a b
  | smul c x _ a => exact smul c x a

variable (q : Comparison R k ν C Y)

theorem left {f : B →ₗ[R] C} {F : D →ₗ[k] Y} (a : p.Matches q f F) :
    (m.tensor p).Matches (m.tensor q) (f.lTensor A) (F.lTensor H) :=
  BasisModel.tensor_map m.toBasisModel p.toBasisModel m.toBasisModel q.toBasisModel
    .id .id (fun _ => rfl) f F a

theorem right {f : A →ₗ[R] C} {F : H →ₗ[k] Y} (a : m.Matches q f F) :
    (m.tensor p).Matches (q.tensor p) (f.rTensor B) (F.rTensor D) :=
  BasisModel.tensor_map m.toBasisModel p.toBasisModel q.toBasisModel p.toBasisModel
    f F a .id .id (fun _ => rfl)

theorem assoc :
    ((m.tensor p).tensor q).Matches (m.tensor (p.tensor q))
      (TensorProduct.assoc R A B C).toLinearMap (TensorProduct.assoc k H D Y).toLinearMap :=
  BasisModel.assoc m.toBasisModel p.toBasisModel q.toBasisModel

theorem lid : ((scalar R k).tensor m).Matches m
    (TensorProduct.lid R A).toLinearMap (TensorProduct.lid k H).toLinearMap := by
  intro x
  induction x with
  | add _ _ h j => simp only [map_add,h,j]
  | tmul r x =>
    change m.incl (r • x) = algebraMap R k r • m.incl x
    rw [map_smul,algebraMap_smul]

theorem rid : (m.tensor (scalar R k)).Matches m
    (TensorProduct.rid R A).toLinearMap (TensorProduct.rid k H).toLinearMap := by
  intro x
  induction x with
  | add _ _ h j => simp only [map_add,h,j]
  | tmul x r =>
    change m.incl (r • x) = algebraMap R k r • m.incl x
    rw [map_smul,algebraMap_smul]

end Comparison

end CatLib.ScalarDescent.Quasi
