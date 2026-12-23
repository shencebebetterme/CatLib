/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:32:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.RegularInvariants
public import CatLib.HopfAlgebra.Indicators.Sweedler

/-! # Forward rotation on words ending in a regular tensor factor -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open HopfAlgebra Coalgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H

local notation "T" => tensorPowerObject
local notation "ap" => PivotalPair.append

section
variable {U W : Type u} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W]

/-- A functional on the open output commutes with closing the other outputs. -/
theorem close_trace (f : Module.Dual k U) (A : W →ₗ[k] U ⊗[k] W) :
    LinearMap.trace k W (slice k W U f ∘ₗ (TensorProduct.comm k U W).toLinearMap ∘ₗ A) =
      f (close k U W A) := by
  let b := Module.finBasis k W
  rw [close_basis _ _ _ b,map_sum,LinearMap.trace_eq_matrix_trace k b]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change b.coord i (slice k W U f (TensorProduct.comm k U W (A (b i)))) =
    f (slice k U W (b.coord i) (A (b i)))
  generalize A (b i) = t
  induction t with
  | tmul x y => simp [mul_comm]
  | add t s ht hs => simp only [map_add,ht,hs]

end

variable (X : FiniteModuleRep k H)

omit [FiniteDimensional k H] in
theorem append_operator (m : ℕ) :
    operator k H X ((T) X m) ((ap) X m).hom =
      toConv X.ρ.toLinearMap ^ (m+1) := by
  induction m with
  | zero => exact (operator_start k H X).trans (pow_one _).symm
  | succ m ih =>
    rw [pow_succ',← ih]
    exact operator_step k H X ((T) X m) ((ap) X m).hom

omit [FiniteDimensional k H] in
theorem append_close (m : ℕ) (h : H) (x : X.V) :
    close k X.V ((T) X m).V (strand k H X ((T) X m) ((ap) X m).hom h x) =
      X.ρ (power k H (m+1) h) x := by
  change (operator k H X ((T) X m) ((ap) X m).hom).ofConv h x = _
  rw [append_operator]
  exact congrArg (fun f : WithConv (H →ₗ[k] Module.End k X.V) => f.ofConv h x)
    (map_pow X.ρ.convPostcomp (toConv LinearMap.id) (m+1)).symm

variable (V : PivotalPair (FiniteModuleRep k H)) (d : IntegralCoefficient V.obj)
local notation "W" => tensorPowerObject V.obj
local notation "b" => bidualAutomorphism V.lift

theorem forward_apply (m : ℕ) (w : ((W) m).V) :
    let e := d.remove ((W) m) ((ap) V.obj m)
    e.symm (PivotalPair.step k V m (e w)) =
      slice k ((W) m).V V.obj.V (d.p ∘ₗ (b).symm.toLinearMap)
        (TensorProduct.comm k V.obj.V ((W) m).V
          (strand k H V.obj ((W) m) ((ap) V.obj m).hom d.t d.q w)) := by
  dsimp only
  rw [IntegralCoefficient.remove_symm,← cyclic_step,IntegralCoefficient.remove_apply,
    ((ap) V.obj m).hom.comm]
  let g := (ap) V.obj m
  let u := strand k H V.obj ((W) m) g.hom d.t d.q w
  let y := TensorProduct.comm k V.obj.V ((W) m).V u
  have hi (v : (((W) m) ⊗ V.obj).V) : g.inv.hom.hom (g.hom.hom v) = v :=
    congrArg (fun f => f.hom.hom v) g.hom_inv_id
  change slice k _ _ d.p (g.inv.hom.hom (g.hom.hom ((b).symm.toLinearMap.lTensor _ y))) =
    slice k _ _ _ y
  rw [hi]
  induction y with
  | tmul x z => rfl
  | add x z hx hz => simp only [map_add,hx,hz]

theorem forward (m : ℕ) :
    positive k V m 1 =
      d.p ((b).symm (V.obj.ρ (power k H (m+1) d.t) d.q)) := by
  let e := d.remove ((W) m) ((ap) V.obj m)
  let f := d.p ∘ₗ (b).symm.toLinearMap
  let A := strand k H V.obj ((W) m) ((ap) V.obj m).hom d.t d.q
  rw [positive,zpow_one,← LinearMap.trace_conj' _ e.symm]
  have h : e.symm.conj (PivotalPair.step k V m).toLinearMap =
      slice k _ _ f ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ A :=
    LinearMap.ext (forward_apply V d m)
  rw [h,close_trace,append_close]
  rfl

end CatLib.HopfIndicator
