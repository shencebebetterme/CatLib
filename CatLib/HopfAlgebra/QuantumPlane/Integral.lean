/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:17:50 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Antipode
public import CatLib.HopfAlgebra.QuantumPlane.Basis
public import CatLib.HopfAlgebra.Indicators.PivotalFrobenius
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Integrals on H(ω,m) and a pivotal fiber functor which is not Frobenius -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumPlane
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {n : ℕ} [NeZero n]
variable (d : Data k n)
local notation "Z" => ZMod n
local notation "M" => (d.m.val : ZMod n)
local notation "χ" => d.phase
local notation "A" => Plane d
local notation "x" => gen d Letter.X
local notation "y" => gen d Letter.Y
local notation "g" => gen d Letter.G

open CategoryTheory HopfAlgebra HopfIndicator FiniteModuleRep FusionCenter RelativeModular
open scoped HopfIndicator.PivotalFree
local notation "S" => antipode k («A» := Plane d)
local notation "U" => restrict k (Algebra.ofId k (Plane d))

def integral : A := ∑ r : ZMod n, χ ((M-1)*r) • mon d (-1) (-1) r

theorem integral_ne : integral d ≠ 0 := by
  intro e
  have h := congrArg ((basis d).coord (-1,-1,0)) e
  rw [integral,map_sum,map_zero,Finset.sum_eq_single 0] at h
  · have ht : mon d (-1) (-1) 0 = basis d (-1,-1,0) := (basis_apply d (-1,-1,0)).symm
    simp [-basis_apply,ht,Module.Basis.coord_apply] at h
  · intro r _ hr
    have ht : mon d (-1) (-1) r = basis d (-1,-1,r) := (basis_apply d (-1,-1,r)).symm
    simp [-basis_apply,ht,Module.Basis.coord_apply,hr]
  · simp

theorem integral_g : g * integral d = integral d := by
  unfold integral
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun i => ?_
  rw [mul_smul_comm,g_left,smul_smul,← phase_add,show Equiv.addRight 1 i = i+1 by rfl,
    show (M-1)*i + (-1-M*(-1)) = (M-1)*(i+1) by ring]

theorem integral_mem : integral d ∈ leftIntegrals (Bialgebra.counitAlgHom k A) := by
  let f := Bialgebra.counitAlgHom k A
  have ht (l : Letter) : gen d l * integral d = f (gen d l) • integral d := by
    change _ = Coalgebra.counit (R := k) (gen d l) • integral d
    rw [counit_gen]
    cases l with
    | G => rw [epsilon,one_smul,integral_g]
    | X => simp [integral,Finset.mul_sum,x_left,up,epsilon]
    | Y => simp [integral,Finset.mul_sum,y_left,up,epsilon]
  intro b
  apply generator_induction d (fun a => a * integral d = f a • integral d) _ _ _ _ b
  · simp
  · intro a c ha hc
    rw [add_mul,ha,hc,map_add,add_smul]
  · intro r a ha
    rw [smul_mul_assoc,ha,map_smul,smul_smul,smul_eq_mul]
  · intro l a ha
    rw [mul_assoc,ha,mul_smul_comm,ht,map_mul,smul_smul,mul_comm (f a)]

theorem minus_one : kmn k A (-1) = χ (1-M*M) := by
  apply smul_left_injective k (integral_ne d)
  dsimp only
  rw [← Regular.square_integral (integral_mem d) (integral_ne d)]
  change (S ^ 2) (integral d) = _
  rw [integral,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,square_mon,neg_neg,mul_neg_one,← sub_eq_add_neg,smul_comm]

theorem obstruction (h : M*M ≠ 1) :
    Frobenius (U) ∧ ¬ Frobenius (PivotalPair.map (U)) := by
  refine ⟨PivotalFree.ordinary k A,fun t => ?_⟩
  have e := PivotalFree.necessary k A t
  rw [minus_one,phase_eq_one,sub_eq_zero] at e
  exact h e.symm

variable (k) in
theorem example_five [IsAlgClosed k] [CharZero k] :
    ∃ d : Data k 5, Frobenius (restrict k (Algebra.ofId k (Plane d))) ∧
      ¬ Frobenius (PivotalPair.map (restrict k (Algebra.ofId k (Plane d)))) := by
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 5
  let m : (ZMod 5)ˣ := ⟨2,3,by decide,by decide⟩
  exact ⟨⟨w,hw,m⟩,obstruction _ (show (2 : ZMod 5)*2 ≠ 1 by decide)⟩

end CatLib.QuantumPlane
