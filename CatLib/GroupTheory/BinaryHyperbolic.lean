/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:49:00 +08:00
-/
module

public import CatLib.GroupTheory.AffinePseudosymplectic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.FinCases

/-! # The binary symplectic space Y ⊕ Y* -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]
namespace BinarySymplectic
open Multiplicative
local notation "k" => ZMod 2

def sign (a : k) : ℂˣ := if a = 0 then 1 else -1

theorem sign_add (x y : k) : sign (x+y) = sign x * sign y := by
  fin_cases x <;> fin_cases y <;> norm_num [sign] <;> decide

theorem sign_one {x : k} (e : sign x = 1) : x = 0 := by
  by_contra h
  exact minus_ne_one ((ite_eq_right h).symm.trans e)

variable (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y]

abbrev Space := Multiplicative (Y × Module.Dual k Y)

local notation "B" => Space Y

def value (x y : B) := sign (x.toAdd.2 y.toAdd.1 - y.toAdd.2 x.toAdd.1)

def pairing : (B) →* ((B) →* ℂˣ) :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (value Y x) (by
    intro y z
    simp only [value,toAdd_mul,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
    rw [add_sub_add_comm, sign_add])) (by
      intro x y
      apply MonoidHom.ext
      intro z
      change value Y (x*y) z = value Y x z * value Y y z
      simp only [value,toAdd_mul,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
      rw [add_sub_add_comm, sign_add])

theorem pairing_injective : Function.Injective (pairing Y) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x h
  have e (y : B) : x.toAdd.2 y.toAdd.1 = y.toAdd.2 x.toAdd.1 :=
    sub_eq_zero.mp (sign_one (DFunLike.congr_fun h y))
  apply toAdd.injective
  apply Prod.ext
  · apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro f
    exact (e (ofAdd (0,f))).symm.trans (map_zero _)
  · apply LinearMap.ext
    intro y
    exact e (ofAdd (y,0))

variable [FiniteDimensional (ZMod 2) Y]

instance : Finite (Space Y) :=
  Finite.of_equiv _ (Module.finBasis k (Y × Module.Dual k Y)).equivFun.toEquiv.symm

theorem space_order : Nat.card (B) = 2 ^ (2 * Module.finrank k Y) := by
  change Nat.card (Y × Module.Dual k Y) = _
  rw [Module.natCard_eq_pow_finrank (K := k),Module.finrank_prod,Subspace.dual_finrank_eq,
    two_mul,Nat.card_eq_fintype_card,ZMod.card]

def hyperbolic : BinarySymplectic (Space Y) where
  square x := by
    apply toAdd.injective
    change x.toAdd + x.toAdd = 0
    rw [← two_smul k,show (2 : k) = 0 by decide,zero_smul]
  form := MulEquiv.ofBijective (pairing Y) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨pairing_injective Y,(CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity ..).symm⟩)
  diag x := by
    change value Y x x = 1
    simp [value,sign]

theorem preserves_iff (f : MulAut (B)) : f ∈ (hyperbolic Y).symplectic ↔
    ∀ x y : B, (f x).toAdd.2 (f y).toAdd.1 - (f y).toAdd.2 (f x).toAdd.1 =
      x.toAdd.2 y.toAdd.1 - y.toAdd.2 x.toAdd.1 := by
  have inj : Function.Injective sign := by
    intro a b h
    apply sub_eq_zero.mp
    apply sign_one
    rw [sub_eq_add_neg,sign_add,h,← sign_add,add_neg_cancel]
    rfl
  exact ⟨fun h x y => inj (h x y),fun h x y => congrArg sign (h x y)⟩

end BinarySymplectic
end CatLib
