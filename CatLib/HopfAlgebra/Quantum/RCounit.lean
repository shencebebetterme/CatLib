/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:09:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedQuasitriangular
public import CatLib.HopfAlgebra.ComoduleTensor.InverseAntipode

/-! # Counits of a universal R-matrix

Applying the counit twice to a hexagon makes each partial counit of R
an idempotent. Its invertibility forces it to be one.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorProduct TensorLeg Coalgebra HopfAlgebra
variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "α" => Algebra.TensorProduct.assoc k k k H H H

abbrev counitFirst : T₂ →ₐ[k] H := (Algebra.TensorProduct.lid k H).toAlgHom.comp
  (Algebra.TensorProduct.map (ε) (AlgHom.id k H))

abbrev counitLast : T₂ →ₐ[k] H := (Algebra.TensorProduct.rid k k H).toAlgHom.comp
  (Algebra.TensorProduct.map (AlgHom.id k H) (ε))

abbrev counitFirstTwo : T₃ →ₐ[k] H := counitFirst.comp
  (Algebra.TensorProduct.map (AlgHom.id k H) counitFirst)

abbrev counitLastTwo : T₃ →ₐ[k] H := (Algebra.TensorProduct.rid k k H).toAlgHom.comp
  (Algebra.TensorProduct.map (AlgHom.id k H) ((ε).comp counitLast))

theorem counitFirstTwo_pair (z : H ⊗[k] H) (y : H) :
    counitFirstTwo ((α) (z ⊗ₜ[k] y)) = (ε) (counitFirst z) • y := by
  induction z with
  | tmul a b =>
    change (ε) a • ((ε) b • y) = (ε) ((ε) a • b) • y
    simp [smul_smul]
  | add a b ha hb => simp only [add_tmul, map_add, add_smul, ha, hb]

theorem counitFirst_comul (x : H) : counitFirst ((Δ) x) = x :=
  (QuasiBialgebra.ofBialgebra k H).counit_left x

theorem counitLast_comul (x : H) : counitLast ((Δ) x) = x :=
  (QuasiBialgebra.ofBialgebra k H).counit_right x

theorem counitFirstTwo_deltaFirst (z : H ⊗[k] H) : counitFirstTwo (deltaFirst (Δ) z) = counitFirst z := by
  induction z with
  | tmul a b => exact (counitFirstTwo_pair ((Δ) a) b).trans (by rw [counitFirst_comul]; rfl)
  | add a b ha hb => simp only [map_add, ha, hb]

theorem counitLastTwo_deltaLast (z : H ⊗[k] H) : counitLastTwo (deltaLast (Δ) z) = counitLast z := by
  induction z with
  | tmul a b =>
    change (ε) (counitLast ((Δ) b)) • a = (ε) b • a
    rw [counitLast_comul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem counitFirstTwo_outerTwo (z : H ⊗[k] H) :
    counitFirstTwo (outerTwo z) = counitFirst z := by
  induction z with
  | tmul a b => simp [outerTwo, counitFirstTwo, counitFirst]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem counitFirstTwo_lastTwo (z : H ⊗[k] H) :
    counitFirstTwo (lastTwo z) = counitFirst z := by
  induction z with
  | tmul a b => simp [lastTwo, counitFirstTwo, counitFirst]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem counitLastTwo_outerTwo (z : H ⊗[k] H) :
    counitLastTwo (outerTwo z) = counitLast z := by
  induction z with
  | tmul a b => simp [outerTwo, counitLastTwo, counitLast]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem counitLastTwo_firstTwo (z : H ⊗[k] H) :
    counitLastTwo (firstTwo z) = counitLast z := by
  induction z with
  | tmul a b => simp [firstTwo, counitLastTwo, counitLast]
  | add a b ha hb => simp only [map_add, ha, hb]

section Hopf
variable {H : Type*} [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)

theorem counitFirst_R : counitFirst q.R.val = 1 := by
  have e := congrArg (counitFirstTwo (k := k) (H := H)) q.delta_first
  rw [counitFirstTwo_deltaFirst, map_mul, counitFirstTwo_outerTwo, counitFirstTwo_lastTwo] at e
  let u := onUnits (counitFirst (k := k) (H := H)) q.R
  exact (Units.ext_iff.mp (mul_left_cancel (a := u) (b := u) (c := 1)
    (by rw [mul_one]; exact Units.ext e.symm)))

theorem counitLast_R : counitLast q.R.val = 1 := by
  have e := congrArg (counitLastTwo (k := k) (H := H)) q.delta_last
  rw [counitLastTwo_deltaLast, map_mul, counitLastTwo_outerTwo, counitLastTwo_firstTwo] at e
  let u := onUnits (counitLast (k := k) (H := H)) q.R
  exact Units.ext_iff.mp (mul_left_cancel (a := u) (b := u) (c := 1)
    (by rw [mul_one]; exact Units.ext e.symm))

end Hopf
end CatLib.QuasitriangularStructure
