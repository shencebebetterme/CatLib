/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:37:43 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Polynomial
public import CatLib.HopfAlgebra.Exponent.Twist

/-! # The quasi-exponent is the unipotence period of the double braiding -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {x y : A}

theorem Near.tensor (K : Type*) [Field K] [Algebra K A] (h : Near x y) :
    Near (x ⊗ₜ[K] x) (y ⊗ₜ[K] y) := by
  let l := (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A)
  let r := (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A)
  have c (a b : A) : Commute (l a) (r b) := by
    simp [Commute,SemiconjBy,l,r,Algebra.TensorProduct.tmul_mul_tmul]
  have t : Commute (l x * r x) (l y * r y) :=
    ((h.comm.map l).mul_right (c x y)).mul_left ((c y x).symm.mul_right (h.comm.map r))
  have e := ((h.map l).mul_right (c x x) (c y x)).trans
    ((h.map r).mul_left (c y x) (c y y)) t
  simpa [l,r,Algebra.TensorProduct.tmul_mul_tmul] using e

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

local notation "Δ" => Bialgebra.comulAlgHom k (B)
local notation "M" => monodromy k H

omit [CharZero k] in
theorem monodromy_near (n : ℕ) : IsNilpotent ((M)^n - 1) ↔
    Near (((U)^n) ⊗ₜ[k] ((U)^n)) ((Δ) ((U)^n)) := by
  have c : Commute ((M)^n) ((Δ) ((U)^n)) := ((q).monodromy_commutes_delta _).pow_left _
  have g := ((q).drinfeldUnit.isUnit.pow n).map (Δ)
  rw [← monodromy_power k H (drinfeld_delta k H)]
  have e := g.isNilpotent_unit_mul_of_commute_iff (c.sub_left (Commute.one_left _))
  rw [mul_sub,mul_one] at e
  exact ⟨fun h => ⟨(Commute.refl _).mul_left c, e.mpr h⟩, fun h => e.mp h.nil⟩

/-- Taking torsion parts of the coproduct identity makes the torsion
part of a Drinfeld power grouplike whenever the monodromy power is unipotent. -/
theorem groupLike_part (n : ℕ) (h : IsNilpotent ((M)^n - 1)) :
    IsGroupLikeElem k (part k H ^ n) := by
  let a := part k H ^ n
  have e : a ^ bound k H = 1 := by unfold a; rw [pow_right_comm, part_pow, one_pow]
  have : Nontrivial (B) := ⟨0,1,fun d => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k (B)) d)⟩
  apply groupLike_of_delta (fun d => one_ne_zero (α := B)
    (e.symm.trans (by change a = 0 at d; rw [d,zero_pow (bound_pos k H).ne'])))
  have p : Near ((U)^n) a := (near_part k H).pow n
  have c : Commute (((U)^n) ⊗ₜ[k] ((U)^n)) ((Δ) a) := by
    rw [← monodromy_power k H (drinfeld_delta k H)]
    exact (p.comm.map (Δ)).mul_left (((q).monodromy_commutes_delta a).pow_left n)
  exact Near.unique k (bound_pos k H)
    (((monodromy_near k H n).mp h).trans (p.map (Δ)) c) (p.tensor k)
    (by change ((Δ) a)^bound k H = 1; rw [← map_pow,e,map_one]) (by rw [Algebra.TensorProduct.tmul_pow,e];rfl)

theorem monodromy_test (n : ℕ) : qexp k H ∣ n ↔ IsNilpotent ((M)^n - 1) := by
  constructor
  · intro d
    have p : Near ((U)^n) 1 := ⟨.one_right _, (QuasiExponent.dvd_iff k H n).mp d⟩
    have g := p.map (Δ)
    rw [map_one] at g
    have c : Commute (((U)^n) ⊗ₜ[k] ((U)^n)) ((Δ) ((U)^n)) := by
      rw [← monodromy_power k H (drinfeld_delta k H)]
      exact (Commute.refl _).mul_left (((q).monodromy_commutes_delta _).pow_left _)
    exact (monodromy_near k H n).mpr ((p.tensor k).trans g.symm c)
  · intro h
    exact orderOf_dvd_iff_pow_eq_one.mpr
      (grouplike_polynomial k H (pow_mem (part_mem k H) n) (groupLike_part k H n h))

open CategoryTheory
variable {H} {A' : Type u} [Ring A'] [HopfAlgebra k A'] [FiniteDimensional k A']
    (F : FiniteModuleRep k H ⥤ FiniteModuleRep k A') [F.Monoidal] [F.IsEquivalence]

include F in
theorem invariant : qexp k H = qexp k A' := by
  have e (n : ℕ) : qexp k H ∣ n ↔ qexp k A' ∣ n := by
    rw [monodromy_test, monodromy_test]
    exact exists_congr fun m => tensor_invariant k F n m
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

variable {k} {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

/-- Theorem 3.3, quasi-exponent invariance. -/
theorem twist :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    qexp k (TwistedBy J) = qexp k H := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := FiniteModuleRep.retagMonoidal J hJ
  exact (invariant k (FiniteModuleRep.retagEquivalence J).functor).symm

end CatLib.QuasiExponent
