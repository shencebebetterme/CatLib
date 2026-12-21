/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:01:06 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Multiplication

/-! # The finite Hopf algebroid and its tensor category of modules -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
open scoped ModuleCat
variable (k R A : Type u) [Field k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
namespace Presentation
open FiniteEilenbergWatts Functor.LaxMonoidal
variable {k R A} [FiniteDimensional k R] [IsNoetherianRing R]
    [MonoidalCategory (FGModuleCat.{u} A)] (p : Presentation k R A) [p.U.Monoidal]
local notation "J" => 𝟙_ (FGModuleCat A)
local notation "G" => regular A
open Functor.Monoidal Functor.OplaxMonoidal
local notation "H" => CategoryTheory.Functor.obj (Presentation.U p) (regular A)

variable {X Y : FGModuleCat.{u} A}

/-- The usual action on a tensor of two modules for any expansion of Δ(a). -/
theorem module_tensor {a : A} {l : List (A × A)} (h : p.total l = p.delta a) (x : X) (y : Y) :
    a • p.pure X Y x y = (l.map fun t => p.pure X Y (t.1 • x) (t.2 • y)).sum := by
  apply (p.tensorCoord X Y).injective
  rw [← delta_action,← h]
  clear h
  induction l with
  | nil =>
    change (p.U.map (element X x) ⊗ₘ p.U.map (element Y y)).hom.hom.hom 0 =
      p.tensorCoord X Y 0
    rw [map_zero,map_zero]
  | cons t l ih =>
    have z : p.total (t :: l) = p.simpleTensor t + p.total l := rfl
    rw [z,List.map_cons,List.sum_cons,map_add,tensorCoord_pure]
    unfold applyMap at *
    rw [map_add,ih,simpleTensor,pair_map,← coord_map,← coord_map]
    rfl

/-- The action on the tensor unit is a ⋅ r = ε(a s(r)). -/
theorem module_unit (a : A) (r : R) :
    p.unitCoord (a • p.unitCoord.symm r) = p.eps (a * p.source r) := by
  have h : p.unitCoord.symm r = p.source r • p.one :=
    (AddEquiv.symm_apply_eq _).mpr (p.unit_source r).symm
  rw [h,eps_apply,mul_smul]

/-- The algebra laws beyond the base coalgebra. The latter lives on the
restriction of the regular module along the commuting source and target.
Products use arbitrary finite sums, with no chosen section of the quotient. -/
structure Laws : Prop where
  base : ∀ (r : R) (s : Rᵐᵒᵖ), Commute (p.source r) (p.target s)
  range : ∀ a, p.InTakeuchi (p.delta a)
  unit : p.delta 1 = p.simpleTensor (1,1)
  expand : ∀ z, ∃ l, p.total l = z
  mul : ∀ {a b l m}, p.total l = p.delta a → p.total m = p.delta b →
    p.total (m.flatMap fun y => l.map (· * y)) = p.delta (a*b)
  counit_one : p.eps 1 = 1
  source : ∀ a b, p.eps (a * p.source (p.eps b)) = p.eps (a*b)
  target : ∀ a b, p.eps (a * p.target (.op (p.eps b))) = p.eps (a*b)
  tensor_action : ∀ {a l}, p.total l = p.delta a →
    ∀ (X Y : FGModuleCat.{u} A) (x : X) (y : Y),
      a • p.pure X Y x y = (l.map fun t => p.pure X Y (t.1 • x) (t.2 • y)).sum
  unit_action : ∀ a r, p.unitCoord (a • p.unitCoord.symm r) = p.eps (a * p.source r)

theorem laws : p.Laws :=
  ⟨p.commute,p.delta_takeuchi,p.delta_one,p.expansion,p.delta_mul,p.eps_one,
    p.eps_source,p.eps_target,fun h _ _ => p.module_tensor h,p.module_unit⟩

end Presentation

/-- Bruguières–Lack–Virelizier, Theorem 7.6. The Hopf condition is the
invertibility of both fusion operators, as in §7.2. -/
theorem reconstruction (k : Type u) [Field k] (C : Type v) [Category.{u} C]
    [FiniteTensorCategory k C] :
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra k R) (_ : FiniteDimensional k R)
      (_ : IsNoetherianRing R)
      (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
      (_ : MonoidalCategory (FGModuleCat.{u} A)) (p : Presentation k R A) (_ : p.U.Monoidal),
      p.Laws ∧ HasHopfMonad k R A p ∧
      ∃ E : C ≌ FGModuleCat.{u} A, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨R,r,c,d,n,A,a,b,f,q,p,s,h⟩ := modules k C
  exact ⟨R,r,c,d,n,A,a,b,f,q,p,s,p.laws,h⟩

end CatLib.HopfAlgebroid
