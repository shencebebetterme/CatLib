/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:45:11 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Antipode
public import CatLib.HopfAlgebra.QuasiExponent.Monodromy

/-! # Uniqueness of the unipotent solution of the higher balancing equation -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

set_option maxHeartbeats 800000
variable [CharZero k]

open QuasitriangularStructure
local notation "Δ" => Bialgebra.comulAlgHom k (B)

/-- A unipotent grouplike is trivial in characteristic zero. -/
theorem groupLike_eq_one {x : B} (g : IsGroupLikeElem k x) (h : IsNilpotent (x - 1)) :
    x = 1 := by
  have : Nontrivial (B) := ⟨0,1,fun e => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k (B)) e)⟩
  exact Near.torsion_eq k (Module.finrank_pos (R := k) (M := B)) ⟨.one_right _,h⟩
    (orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_finrank_of_isGroupLikeElem k (B) g))
    (one_pow _)

theorem unique_solution {n : ℕ} (d : qexp k H ∣ n) {a : B}
    (nil : IsNilpotent (a - 1))
    (h : (Δ) a * monodromy k H ^ n = a ⊗ₜ[k] a) : a = (U)^n := by
  let u := (q).drinfeldUnit ^ n
  let x := a * u.inv
  have e : a = x * u.val := by simp [x,mul_assoc]
  have c : Commute x u.val := (central k H d x).symm
  have g : Near a 1 := ⟨.one_right _,nil⟩
  have r : Near u.val 1 := ⟨.one_right _,(QuasiExponent.dvd_iff k H n).mp d⟩
  have w : Near a u.val := g.trans r.symm (by rw [e]; exact c.mul_left (.refl _))
  have hn : IsNilpotent (x - 1) := by
    apply (u.isUnit.isNilpotent_mul_unit_of_commute_iff (c.sub_left (.one_left _))).mp
    rw [sub_mul,one_mul,← e]
    exact w.nil
  have : Nontrivial (B) := ⟨0,1,fun v => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k (B)) v)⟩
  have hg : IsGroupLikeElem k x := by
    apply groupLike_of_delta (by simpa using hn.isUnit_add_one.ne_zero)
    rw [e, map_mul, mul_assoc,← Algebra.TensorProduct.tmul_mul_tmul] at h
    have t : (Δ) u.val * monodromy k H ^ n = u.val ⊗ₜ[k] u.val :=
      monodromy_power k H (drinfeld_delta k H) n
    rw [t] at h
    exact (tensorSquareUnit (k := k) u).isUnit.mul_left_inj.mp h
  exact e.trans (by rw [groupLike_eq_one k H hg hn,one_mul]; rfl)

/-- Proposition 3.2 for all grouplikes of the double and every n. -/
theorem unipotent_product {n : ℕ} {x : B} (g : IsGroupLikeElem k x)
    (h : IsNilpotent (x * (U)^n - 1)) : x = 1 := by
  have balance : (Δ) (x * (U)^n) * monodromy k H ^ n =
      (x * (U)^n) ⊗ₜ[k] (x * (U)^n) := by
    rw [map_mul,mul_assoc,monodromy_power k H (drinfeld_delta k H),
      show (Δ) x = _ from g.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul]
  let a := x * (U)^n
  have r : Near a 1 := ⟨.one_right _,h⟩
  have s := r.map (Δ)
  rw [map_one] at s
  have c : Commute (monodromy k H ^ n) ((Δ) a) := ((q).monodromy_commutes_delta a).pow_left n
  have u : IsUnit a := by simpa using r.nil.isUnit_add_one
  have b : Near (a ⊗ₜ[k] a) ((Δ) a) :=
    (r.tensor k).trans s.symm (by
      rw [← show (Δ) a * monodromy k H ^ n = a ⊗ₜ[k] a from balance]
      exact (Commute.refl _).mul_left c)
  have d : qexp k H ∣ n := by
    apply (monodromy_test k H n).mpr
    apply ((u.map (Δ)).isNilpotent_unit_mul_of_commute_iff (c.sub_left (.one_left _))).mp
    rw [mul_sub,mul_one,show (Δ) a * monodromy k H ^ n = _ from balance]
    exact b.nil
  have eq := unique_solution k H d h balance
  exact ((q).drinfeldUnit.isUnit.pow n).mul_left_inj.mp (eq.trans (one_mul _).symm)

end CatLib.QuasiExponent
