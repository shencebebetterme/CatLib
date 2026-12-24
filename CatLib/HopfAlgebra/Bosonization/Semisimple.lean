/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:16:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Hopf
public import CatLib.HopfAlgebra.IntegralPairingRight
public import CatLib.HopfAlgebra.QuantumDouble.SemisimpleIntegrals
public import CatLib.HopfAlgebra.QuasiRep.Hopf

/-! # Maschke's theorem for the smash product -/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld.Bosonization
open Coalgebra OrderedPresentation
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H V : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring V] [Algebra k V] [Coalgebra k V] (b : BraidedHopfAlgebra k H V)

local notation "A" => Smash b

open IntegralPairing HopfAlgebra

theorem right_integral {t : V} {w : H} (ht : t ∈ rightIntegrals (augmentation b))
    (hw : w ∈ rightIntegrals (Bialgebra.counitAlgHom k H)) :
    j b t * i b w ∈ rightIntegrals (Bialgebra.counitAlgHom k (A)) := by
  have f (y : V) : t * y = counit (R := k) y • t := ht y
  have g (h : H) : w * h = counit (R := k) h • w := hw h
  have e (x : V) : j b t * i b w * j b x =
      counit (R := k) x • (j b t * i b w) := by
    let r := ℛ k w
    rw [mul_assoc,cross_mul b w x r,Finset.mul_sum]
    simp only [← mul_assoc,← map_mul,f,b.counit_action,map_smul,smul_mul_assoc]
    simp only [mul_comm (counit (R := k) _ : k) (counit (R := k) x),mul_smul,
      ← Finset.smul_sum,← mul_smul_comm,← map_smul (i b),← Finset.mul_sum,← map_sum,
      sum_counit_smul]
  intro a
  change _ = counitAlg b a • _
  induction a using induction b with
  | prod x h =>
    rw [← mul_assoc,e,smul_mul_assoc,mul_assoc,← map_mul,g,map_smul,mul_smul_comm,
      map_mul,counit_j,counit_i,mul_smul]
  | add s t hs ht => rw [mul_add,hs,ht,map_add,add_smul]

theorem maschke_right (K : Type u) [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]
    {t : K} (ht : t ∈ rightIntegrals (Bialgebra.counitAlgHom k K))
    (hn : counit (R := k) t = 1) : IsSemisimpleRing K := by
  have e : counit (R := k) (antipode k t) ≠ 0 := by rw [counit_antipode,hn]; exact one_ne_zero
  have nz : antipode k t ≠ 0 := fun h => e (by rw [h,map_zero])
  exact ((QuasiBialgebra.ofBialgebra_isQuasiHopf k K).semisimple_iff_counit_ne_zero
    (antipode_mem_left k K ht) nz).mpr e

theorem semisimple [FiniteDimensional k V] [FiniteDimensional k H]
    [IsSemisimpleRing V] [IsSemisimpleRing H] : IsSemisimpleRing (Smash b) := by
  obtain ⟨t,ht,nt⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (augmentation b)
  obtain ⟨w,hw,nw⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  apply maschke_right (A) (right_integral b ((hasCoincidentIntegrals_of_isSemisimpleRing _).le ht)
    ((hasCoincidentIntegrals_of_isSemisimpleRing _).le hw))
  change counit (R := k) t = 1 at nt
  change counit (R := k) w = 1 at nw
  rw [counit_eq,map_mul,counit_j,counit_i,nt,nw,one_mul]

end CatLib.YetterDrinfeld.Bosonization
