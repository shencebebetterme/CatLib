/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:11:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusTop
public import CatLib.HopfAlgebra.Quantum.IntegralSimple
public import CatLib.HopfAlgebra.Representation.Laws
public import CatLib.HopfAlgebra.Irreducible

/-! # Uniqueness of simple highest-weight modules at odd order

One integral highest vector determines the simple representation.
To compare with a second representation no grading on the latter
is needed. The weight and the period binomial eigenvalues suffice.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory Hopf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
    {a : ι → ℤ} {X : WeightModule D} {x : X.obj.V}
    {Y : FiniteModuleRep k (Specialized D)} {y : Y.V}
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "S" => Specialized D

variable (hx : Highest D X.obj a x) (hn : x ≠ 0) (hi : X.IntegralWeight a x)
  (hy : Highest D Y a y)
  (hχ : ∀ i, ∃ c : k, X.obj.ρ (toralBinomial D i 0 l) x = c • x ∧
      Y.ρ (toralBinomial D i 0 l) y = c • y)
  [Fintype ι] (hc : D.toCartanDatum.IsFiniteType)

include odd hl hp hx hn hi hy hχ hc in
private theorem common_top (r : S) : ∃ t : S, ∃ c : k,
    X.obj.ρ t x = x ∧ Y.ρ t y = y ∧
    X.obj.ρ t (X.obj.ρ r x) = c • x ∧ Y.ρ t (Y.ρ r y) = c • y := by
  let Z : FiniteModuleRep k S := { V := ModuleCat.of k (X.obj.V × Y.V), ρ := prodRep X.obj.ρ Y.ρ }
  let z : Z.V := (x,y)
  have hz : Highest D Z a z := by
    exact ⟨fun i => Prod.ext (hx.weight i) (hy.weight i),
      fun i n hn => Prod.ext (hx.killed i n hn) (hy.killed i n hn)⟩
  have hzχ (i : ι) : ∃ c : k, Z.ρ (toralBinomial D i 0 l) z = c • z := by
    obtain ⟨c,ex,ey⟩ := hχ i
    exact ⟨c,Prod.ext ex ey⟩
  choose f hf using hz.binomial_scalar odd hl hp hzχ
  have val (i : ι) (c : ℤ) (t n : ℕ) (e : a i + c = n) :
      f i c t = quantumChoose (D.param i) n t := by
    exact smul_left_injective k hn ((show X.obj.ρ (toralBinomial D i c t) x =
      f i c t • x from congrArg Prod.fst (hf i c t)).symm.trans (hi.binomial i c n t e))
  let ch : TopCharacter D Z a z := ⟨hz,f,hf,val⟩
  obtain ⟨t,ht,c,ec⟩ := ch.project_orbit hc r
  exact ⟨t,c,congrArg Prod.fst ht,congrArg Prod.snd ht,congrArg Prod.fst ec,
    congrArg Prod.snd ec⟩

omit [CharZero k] [Fintype ι] in
private theorem surjective_eval (hs : IsIrreducibleRep Y.ρ) (hn : y ≠ 0) :
    Function.Surjective (Y.eval y) := by
  apply LinearMap.range_eq_top.mp
  refine (hs.2 _ ?_).resolve_left ?_
  · rintro r _ ⟨t,rfl⟩
    exact ⟨r*t,by rw [FiniteModuleRep.eval_apply, map_mul]; rfl⟩
  · intro he
    have m : y ∈ LinearMap.range (Y.eval y) := ⟨1,by simp⟩
    rw [he,Submodule.mem_bot] at m
    exact hn m

include odd hl hp hx hn hi hy hχ hc

theorem Highest.equiv_of_period [Simple X] (hs : IsIrreducibleRep Y.ρ) (ny : y ≠ 0) :
    ∃ e : X.obj.V ≃ₗ[k] Y.V, e x = y ∧ IsRepHom X.obj.ρ Y.ρ e.toLinearMap := by
  have top := common_top odd hl hp hx hn hi hy hχ hc
  have cx := (hi.generates hn).cyclic
  have sx : Function.Surjective (X.obj.eval x) := cx x hn
  have sy := surjective_eval hs ny
  have le : LinearMap.ker (X.obj.eval x) ≤ LinearMap.ker (Y.eval y) := by
    intro r hr
    change X.obj.ρ r x = 0 at hr
    change Y.ρ r y = 0
    by_contra ne
    obtain ⟨s,es⟩ := surjective_eval hs ne y
    rw [FiniteModuleRep.eval_apply] at es
    obtain ⟨t,c,_,ey,ax,ay⟩ := top (s*r)
    rw [map_mul, Module.End.mul_apply, hr, map_zero, map_zero] at ax
    rw [map_mul, Module.End.mul_apply, es, ey,
      (smul_eq_zero.mp ax.symm).resolve_right hn, zero_smul] at ay
    exact ny ay
  let f := LinearMap.liftOfSurjective sx ⟨Y.eval y,le⟩
  have ef (r : S) : f (X.obj.ρ r x) = Y.ρ r y :=
    LinearMap.equivOfSurjective_apply sx le (m := r)
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      obtain ⟨r,rfl⟩ := sx v
      rw [FiniteModuleRep.eval_apply, ef] at hv
      rw [FiniteModuleRep.eval_apply]
      by_contra ne
      obtain ⟨s,es⟩ := cx _ ne x
      obtain ⟨t,c,ex,_,ax,ay⟩ := top (s*r)
      rw [map_mul, Module.End.mul_apply, hv, map_zero, map_zero] at ay
      rw [map_mul, Module.End.mul_apply, es, ex,
        (smul_eq_zero.mp ay.symm).resolve_right ny, zero_smul] at ax
      exact hn ax
    · intro v
      obtain ⟨r,rfl⟩ := sy v
      exact ⟨_,ef r⟩
  refine ⟨LinearEquiv.ofBijective f bij, by simpa using ef 1, fun r => ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨s,rfl⟩ := sx v
  change f (X.obj.ρ r (X.obj.ρ s x)) = Y.ρ r (f (X.obj.ρ s x))
  rw [← Module.End.mul_apply, ← map_mul, ef, ef, map_mul, Module.End.mul_apply]

end CatLib.QuantumGroup.Lusztig
