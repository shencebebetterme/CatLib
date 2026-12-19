/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:32:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFourSimple

/-! # Single deletions can all succeed on an irreducible tuple of order-three motions -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.FourReflections
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "V" => Fin 4 → ℂ

variable {S : Finset ℕ} {p q : S} {a : S → Fin 4}
local notation "u₀" => (fun _ : Fin 4 => (-(1:ℂ) / 2))

theorem constant_ne : u₀ ≠ 0 := by
  intro h
  have e := congrFun h 0
  norm_num at e

theorem deletion (inj : Set.InjOn a ↑(active p q)) :
    u₀ ∈ deletedValues p q (motion ∘ a) := by
  simp only [deletedValues,Submodule.mem_iInf]
  intro j hj
  refine ⟨unitVec (a j),fun i hi => ?_⟩
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
  exact off_diagonal (fun h => ne (inj mem hj h))

theorem equal_motion {i j : Fin 4} (ne : j ≠ i) (x : V) (h : motion j x = motion i x) :
    x i = 0 := by
  have eq := change_signs x i j ne.symm
  have e : motion i (motion i (motion i x)) = x :=
    DFunLike.congr_fun (motion_cube i) x
  rw [h,e] at eq
  have t := congrFun eq i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unitVec,ite_true,ite_eq_right ne] at t
  linear_combination t / 2

variable (onto : ∀ i, ∃ j ∈ active p q, a j = i)
include onto

theorem no_common : testValues (motion ∘ a) (active p q) = ⊥ := by
  apply bot_unique
  rintro u ⟨x,h⟩
  have same (i : Fin 4) : motion i x - x = u := by
    obtain ⟨j,hj,rfl⟩ := onto i
    exact h j hj
  have z : x = 0 := by
    funext i
    obtain ⟨j,ne⟩ := exists_ne i
    exact equal_motion ne x (sub_left_inj.mp ((same j).trans (same i).symm))
  have t := same 0
  rw [z,map_zero,sub_zero] at t
  exact t.symm

theorem full_span : total p q (motion ∘ a) = ⊤ := by
  let X := total p q (motion ∘ a)
  have mem (i : Fin 4) (x : V) : motion i x - x ∈ X := by
    obtain ⟨j,hj,rfl⟩ := onto i
    have sub := Finset.le_sup
      (f := fun j => LinearMap.range (motion (a j) - 1)) hj
    exact sub ⟨x,rfl⟩
  apply irreducible X
  · intro i x hx
    simpa only [sub_add_cancel] using X.add_mem (mem i x) hx
  intro e
  have h := mem 0 (unitVec 1)
  rw [off_diagonal (by decide : (0 : Fin 4) ≠ 1),e] at h
  exact constant_ne h

end CatLib.Frobenius.External.Chord.PacketTest.FourReflections
