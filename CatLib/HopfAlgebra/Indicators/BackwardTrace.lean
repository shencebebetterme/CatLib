/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:34:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.ForwardTrace

/-! # Closing a backwards cyclic shift in a representation -/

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

local notation "S" => antipode k (A := H)

omit [FiniteDimensional k H] in
theorem reverse_step (m : ℕ) {h : H} {ι : Type*} (r : Coalgebra.Repr k h ι) :
    reversePower k H (m+1) (S h) =
      ∑ i ∈ r.index, reversePower k H m (S (r.left i)) * S (r.right i) := by
  rw [← integerPower_neg,integerPower,Nat.cast_succ,neg_add,zpow_add,zpow_neg (n := 1),
    zpow_one,Units.val_mul,r.convMul_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· * S (r.right i)) (integerPower_neg k H m (r.left i))

variable (X : FiniteModuleRep k H) (p : Module.Dual k X.V)
local notation "W" => tensorPowerObject X

/-- Contract the last position of a right-associated word. -/
def last (m : ℕ) : ((W) (m+1)).V →ₗ[k] ((W) m).V :=
  slice k _ _ p ∘ₗ ((ap) X m).inv.hom.hom

omit [FiniteDimensional k H] in
theorem last_succ (m : ℕ) (x : X.V) (w : ((W) (m+1)).V) :
    last X p (m+1) (x ⊗ₜ[k] w) = x ⊗ₜ[k] last X p m w := by
  let Y := (W) m
  change slice k (X.V ⊗[k] Y.V) X.V p
      ((TensorProduct.assoc k X.V Y.V X.V).symm (x ⊗ₜ[k] (((ap) X m).inv.hom.hom w))) =
    x ⊗ₜ[k] slice k Y.V X.V p (((ap) X m).inv.hom.hom w)
  generalize ((ap) X m).inv.hom.hom w = t
  change Y.V ⊗[k] X.V at t
  induction t with
  | tmul y z => exact (TensorProduct.tmul_smul (p z) x y).symm
  | add t s ht hs => simp only [TensorProduct.tmul_add,map_add,ht,hs]

def back (m : ℕ) (h : H) (x : X.V) : Module.End k ((W) m).V :=
  ((W) m).ρ h ∘ₗ last X p m ∘ₗ TensorProduct.mk k X.V ((W) m).V x

omit [FiniteDimensional k H] in
theorem back_trace_succ (m : ℕ) {h : H} {ι : Type*} (r : Coalgebra.Repr k h ι)
    (x : X.V) :
    LinearMap.trace k _ (back X p (m+1) h x) =
      ∑ i ∈ r.index, LinearMap.trace k _ (back X p m (r.right i) (X.ρ (r.left i) x)) := by
  let Y := (W) m
  let F := fun i => TensorProduct.mk k X.V Y.V (X.ρ (r.left i) x) ∘ₗ Y.ρ (r.right i)
  have eq : back X p (m+1) h x = ∑ i ∈ r.index, F i ∘ₗ last X p m := by
    refine LinearMap.ext fun w => ?_
    change (tensor X Y).ρ h (last X p (m+1) (x ⊗ₜ[k] w)) = _
    rw [last_succ,tensor_ρ_apply_tmul,← r.eq,map_sum]
    erw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [eq,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change LinearMap.trace k _ (TensorProduct.mk k X.V Y.V _ ∘ₗ (Y.ρ _ ∘ₗ last X p m)) = _
  rw [LinearMap.trace_comp_comm']
  rfl

theorem back_trace (m : ℕ) (h : H) (x : X.V) :
    LinearMap.trace k _ (back X p m h x) = p (X.ρ (reversePower k H m h) x) := by
  induction m generalizing x h with
  | zero =>
    have he : back X p 0 h x = (counit (R := k) h * p x) • (1 : Module.End k ((W) 0).V) := by
      apply LinearMap.ext_ring
      change counit (R := k) h * (p ((1 : k) • x) * 1) = _ * (1 : k)
      simp
    rw [he,map_smul,LinearMap.trace_one]
    change _ * (Module.finrank k k : k) = p (X.ρ (algebraMap k H (counit (R := k) h)) x)
    rw [X.ρ.commutes]
    change _ = p (counit (R := k) h • x)
    simp
  | succ m ih =>
    obtain ⟨z,rfl⟩ := (finite_antipode_bijective k H).2 h
    rw [back_trace_succ X p m (antipodeRepr k H (ℛ k z)),reverse_step m (ℛ k z),
      map_sum,LinearMap.sum_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih,map_mul]
    rfl


section Inverse
variable (V : PivotalPair (FiniteModuleRep k H)) (d : IntegralCoefficient V.obj)
local notation "Y" => tensorPowerObject V.obj
local notation "B" => bidualAutomorphism V.lift

def turnBack (m : ℕ) : (((Y) m) ⊗ V.obj).V →ₗ[k] ((Y) (m+1)).V :=
  (B).toLinearMap.rTensor ((Y) m).V ∘ₗ
    (TensorProduct.comm k ((Y) m).V V.obj.V).toLinearMap

omit [FiniteDimensional k H] in
theorem inverse_apply (m : ℕ) (f : 𝟙_ (C) ⟶ (Y) (m+1)) :
    ((PivotalPair.step k V m).symm f).hom.hom (1 : k) =
      turnBack V m (((ap) V.obj m).inv.hom.hom (f.hom.hom (1 : k))) := by
  obtain ⟨g,rfl⟩ := (PivotalPair.step k V m).surjective f
  rw [LinearEquiv.symm_apply_apply,← cyclic_step]
  let i := (ap) V.obj m
  have hi (v : (((Y) m) ⊗ V.obj).V) : i.inv.hom.hom (i.hom.hom v) = v :=
    congrArg (fun f => f.hom.hom v) i.hom_inv_id
  change _ = turnBack V m (i.inv.hom.hom (i.hom.hom ((B).symm.toLinearMap.lTensor _
    (TensorProduct.comm k V.obj.V ((Y) m).V (g.hom.hom (1 : k))))))
  rw [hi]
  generalize g.hom.hom (1 : k) = t
  change V.obj.V ⊗[k] ((Y) m).V at t
  induction t with
  | tmul x w =>
    change _ = (B) ((B).symm x) ⊗ₜ[k] w
    rw [LinearEquiv.apply_symm_apply]
  | add x w hx hw => simp only [map_add,← hx,← hw]

def loop (m : ℕ) (u v : H) : Module.End k ((Y) m).V :=
  last V.obj d.p m ∘ₗ TensorProduct.mk k V.obj.V ((Y) m).V ((B) (V.obj.ρ v d.q)) ∘ₗ
    ((Y) m).ρ u

theorem backward_conj (m : ℕ) {ι : Type*} (r : Coalgebra.Repr k d.t ι) :
    (d.remove ((Y) m) ((ap) V.obj m)).symm.conj (PivotalPair.step k V m).symm.toLinearMap =
      ∑ i ∈ r.index, loop V d m (r.left i) (r.right i) := by
  let e := d.remove ((Y) m) ((ap) V.obj m)
  refine LinearMap.ext fun w => ?_
  change e.symm ((PivotalPair.step k V m).symm (e w)) = _
  rw [LinearMap.sum_apply]
  unfold e
  rw [IntegralCoefficient.remove_symm,inverse_apply,IntegralCoefficient.remove_apply]
  let g := (ap) V.obj m
  have hi (v : (((Y) m) ⊗ V.obj).V) : g.inv.hom.hom (g.hom.hom v) = v :=
    congrArg (fun f => f.hom.hom v) g.hom_inv_id
  rw [hi]
  change last V.obj d.p m (turnBack V m ((tensor ((Y) m) V.obj).ρ d.t (w ⊗ₜ[k] d.q))) = _
  rw [tensor_ρ_apply_tmul,← r.eq,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem backward (m : ℕ) {ι : Type*} (r : Coalgebra.Repr k d.t ι) :
    positive k V m (-1) = ∑ i ∈ r.index,
      d.p (V.obj.ρ (reversePower k H m (r.left i)) ((B) (V.obj.ρ (r.right i) d.q))) := by
  let e := d.remove ((Y) m) ((ap) V.obj m)
  rw [positive,zpow_neg_one,← LinearMap.trace_conj' _ e.symm]
  change LinearMap.trace k _ (e.symm.conj (PivotalPair.step k V m).symm.toLinearMap) = _
  rw [backward_conj V d m r,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := TensorProduct.mk k V.obj.V ((Y) m).V ((B) (V.obj.ρ (r.right i) d.q))
  change LinearMap.trace k _ ((last V.obj d.p m ∘ₗ f) ∘ₗ ((Y) m).ρ (r.left i)) = _
  rw [LinearMap.trace_comp_comm']
  exact back_trace V.obj d.p _ _ _

end Inverse

end CatLib.HopfIndicator
