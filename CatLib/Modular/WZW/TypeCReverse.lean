/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:22:38 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCOrbit
public import CatLib.Modular.WZW.MinusculeDual

/-! # Reversing a symplectic vector step -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.C n hn
local notation "V" => Weight.integrableModule (exterior hn hk 1)

theorem vector_self_dual : Nonempty ((V)ᘁ ≅ (V)) := by
  let z : Fin n := ⟨0,by omega⟩
  refine Weight.minuscule_dual _ _ (vector_minuscule hn hk)
    ⟨_,vector_mem hn hk (false,z)⟩ ?_
  rw [Equiv.apply_symm_apply, vector_degree hn hk z rfl]
  rfl

theorem reverse_vector (a c : Weight (T) k)
    (hr : Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V)))) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (V), f ≠ 0 :=
  Weight.reverse_retract a c _ _ (vector_self_dual hn hk) hr

end CatLib.WZW.TypeC
