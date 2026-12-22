/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:12:47 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Constraints
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction

/-! # Evaluation at the regular module identifies its action with the monad -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

variable [FiniteDimensional k H]

def atRegular (X : D) : Points (regular k H) (s.op X) where
  obj := T.obj X
  eval := s.op X
  comm h v := by
    change H at v
    change s.op X (h * v) = _
    rw [s.comm.is_comm.comm h v,s.mul]
    rfl
  universal {Y} b hb := by
    refine ⟨b (1 : H),fun h => ?_,fun g e => ?_⟩
    · change H at h
      have r := hb h (1 : H)
      rw [regular_ρ_apply,mul_one] at r
      exact r.symm
    · have r : g ≫ s.op X 1 = b (1 : H) := e (1 : H)
      rwa [s.one,comp_id] at r

abbrev regularIso (X : D) : s.act (regular k H) X ≅ T.obj X :=
  s.identify (s.atRegular X)

@[reassoc] theorem regular_ev (X : D) (h : H) :
    (s.regularIso X).inv ≫ s.ev (regular k H) X h = s.op X h :=
  s.identify_inv (s.atRegular X) h

theorem regular_hom (X : D) : (s.regularIso X).hom = s.ev (regular k H) X (1 : H) := by
  rw [← cancel_epi (s.regularIso X).inv,Iso.inv_hom_id,s.regular_ev,s.one]

end Family
end SchemeAction
end CatLib