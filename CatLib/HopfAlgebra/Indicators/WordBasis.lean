/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:48:27 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.CyclicTrace
public import CatLib.HopfAlgebra.Indicators.InvariantWords
public import CatLib.HopfAlgebra.Indicators.PartialTrace

/-! # A basis of words and the cyclic operator on a pivotal representation -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.Cyclic
open CategoryTheory MonoidalCategory FiniteModuleRep HigherIndicator.Words
open FusionCenter FusionCenter.PivotalPair Module
open scoped TensorProduct Fin.NatCast
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u v
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "C" => FiniteModuleRep k H
local notation "T" => tensorPowerObject
variable {ι : Type v}

variable (X : FiniteModuleRep k H)

def pure : (m : ℕ) → (Fin m → X.V) → ((T) X m).V
  | 0, _ => (1 : k)
  | m+1, x => x 0 ⊗ₜ[k] pure m (Fin.tail x)

def basis (b : Basis ι k X.V) : (m : ℕ) → Basis (Fin m → ι) k ((T) X m).V
  | 0 => Basis.singleton (Fin 0 → ι) k
  | m+1 => (b.tensorProduct (basis b m)).reindex (Fin.consEquiv (fun _ => ι))

theorem basis_pure (b : Basis ι k X.V) (m : ℕ) (w : Fin m → ι) :
    basis X b m w = pure X m (b ∘ w) := by
  induction m with
  | zero => exact Basis.singleton_apply (Fin 0 → ι) k w
  | succ m ih =>
    erw [basis,Basis.reindex_apply,pure]
    change b.tensorProduct (basis X b m) (w 0,Fin.tail w) = _
    rw [Basis.tensorProduct_apply,ih]
    rfl

theorem coeff_pure (b : Basis ι k X.V) (m : ℕ) (w : Fin m → ι) (x : Fin m → X.V) :
    (basis X b m).repr (pure X m x) w = ∏ i, b.repr (x i) (w i) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_zero]
    change (Basis.singleton (Fin 0 → ι) k).repr (1 : k) w = 1
    simp
  | succ m ih =>
    rw [basis,Basis.repr_reindex_apply,pure,Fin.prod_univ_succ]
    change (b.tensorProduct (basis X b m)).repr _ (w 0,Fin.tail w) = _
    rw [Basis.tensorProduct_repr_tmul_apply,ih,smul_eq_mul,mul_comm]
    rfl

theorem append_pure (m : ℕ) (x : Fin m → X.V) (y : X.V) :
    (PivotalPair.append X m).hom.hom.hom (pure X m x ⊗ₜ[k] y) =
      pure X (m+1) (back x y) := by
  induction m with
  | zero =>
    have h : back x y = front y x := by
      funext i
      obtain rfl : i = 0 := Fin.ext (by simp)
      rfl
    rw [h]
    change ((1 : k) • y) ⊗ₜ[k] (1 : k) = y ⊗ₜ[k] (1 : k)
    rw [one_smul]
  | succ m ih =>
    obtain ⟨⟨i,v⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => X.V)).surjective x
    change (PivotalPair.append X (m+1)).hom.hom.hom (pure X (m+1) (front i v) ⊗ₜ[k] y) =
      pure X (m+2) (back (front i v) y)
    rw [back_front]
    simp only [pure,front,Fin.cons_zero,Fin.tail_cons]
    exact congrArg (fun z => i ⊗ₜ[k] z) (ih v)

variable (V : PivotalPair (FiniteModuleRep k H)) (hv : bidualAutomorphism V.lift = 1)
local notation "W" => tensorPowerObject V.obj
include hv

theorem cyclic_pure (m : ℕ) (x : Fin (m+1) → V.obj.V) :
    cyclicMap V m (pure V.obj (m+1) x) = pure V.obj (m+1) (left x) := by
  obtain ⟨⟨i,v⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => V.obj.V)).surjective x
  change cyclicMap V m (pure V.obj (m+1) (front i v)) = pure V.obj (m+1) (left (front i v))
  rw [left_front,cyclicMap,hv]
  simp only [pure,front,Fin.cons_zero,Fin.tail_cons]
  exact append_pure _ _ _ _

theorem cyclic_power (m j : ℕ) (b : Basis ι k V.obj.V) (w : Fin (m+1) → ι) :
    (cyclicMap V m ^ j) (basis V.obj b (m+1) w) =
      basis V.obj b (m+1) (w ∘ shift (m+1) j) := by
  simp only [basis_pure]
  suffices e : ∀ i : ℕ, (cyclicMap V m ^ i) (pure V.obj (m+1) (b ∘ w)) =
      pure V.obj (m+1) (left^[i] (b ∘ w)) by
    rw [e]
    congr 1
    funext a
    rw [left_iterate,Function.comp_apply,Function.comp_apply,Function.comp_apply,shift_nat]
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ih,cyclic_pure V hv,Function.iterate_succ_apply']

end CatLib.HopfIndicator.Cyclic
