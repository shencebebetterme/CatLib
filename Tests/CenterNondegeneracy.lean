/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:47:27 +08:00
-/
import CatLib.FusionCategory.Center.MugerNondegenerate

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]

example : IsMugerNondegenerate (Center C) := isMugerNondegenerate_center k

example (Z : Center C) (h : ∀ Y : Center C, Centralizes Z Y) :
    ∃ n : ℕ, Nonempty (Z ≅ ⨁ fun _ : Fin n => 𝟙_ (Center C)) :=
  (congrFun (isMugerNondegenerate_center (C := C) k) Z).mp (fun Y _ => h Y)

#print axioms CatLib.FusionCenter.isMugerNondegenerate_center
