/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:19:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid
public import CatLib.RepresentationTheory.Projective.Basic

/-! # The reduced Burau representation in symmetric coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.Burau
open Module

variable {k : Type*} [Field k] {d : ℕ} (v : kˣ)

/-- The change of coordinates at a single positive crossing. The usual
Burau parameter is `v²`. Both neighbouring coefficients are `-v`. -/
def changeVector (i j : Fin d) : k :=
  if i = j then -((v:k)^2+1)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(v:k) else 0

/-- Rank-one form of the crossing. -/
def step (i : Fin d) : Module.End k (Fin d → k) :=
  1 + (LinearMap.proj i).smulRight (changeVector (d := d) v i)

theorem step_apply (i : Fin d) (x : Fin d → k) (j : Fin d) :
    step v i x j = x j + x i * changeVector v i j := rfl

theorem step_self (i : Fin d) (x : Fin d → k) : step v i x i = -(v:k)^2 * x i := by
  rw [step_apply]
  simp only [changeVector, ite_true]
  ring

theorem step_inv_step (i : Fin d) (x : Fin d → k) :
    step v⁻¹ i (step v i x) = x := by
  ext j
  rw [step_apply, step_self, step_apply]
  simp only [changeVector, Units.val_inv_eq_inv_val]
  split_ifs <;> field_simp [v.ne_zero] <;> ring

def crossing (i : Fin d) : (Fin d → k) ≃ₗ[k] (Fin d → k) where
  toLinearMap := step v i
  invFun := step v⁻¹ i
  left_inv := step_inv_step v i
  right_inv := by intro x; simpa using step_inv_step v⁻¹ i x

theorem far (i j : Fin d) (h : i.val + 1 < j.val) :
    crossing v i * crossing v j = crossing v j * crossing v i := by
  have hij : changeVector v i j = 0 := by unfold changeVector; split_ifs <;> first | omega | rfl
  have hji : changeVector v j i = 0 := by unfold changeVector; split_ifs <;> first | omega | rfl
  ext x l
  change step v i (step v j x) l = step v j (step v i x) l
  simp only [step_apply, hij, hji]
  ring

theorem near (i j : Fin d) (h : j.val = i.val + 1) :
    crossing v i * crossing v j * crossing v i = crossing v j * crossing v i * crossing v j := by
  have hij : changeVector v i j = -(v:k) := by unfold changeVector; split_ifs <;> first | omega | rfl
  have hji : changeVector v j i = -(v:k) := by unfold changeVector; split_ifs <;> first | omega | rfl
  have hd (i : Fin d) : changeVector v i i = -((v:k)^2+1) := by simp [changeVector]
  ext x l
  change step v i (step v j (step v i x)) l = step v j (step v i (step v j x)) l
  simp only [step_apply, hij, hji, hd]
  ring

variable {n : ℕ}

/-- The reduced Burau action of the Artin group. -/
def action (n : ℕ) : GroupOn n →* ((Fin (n-1) → k) ≃ₗ[k] (Fin (n-1) → k)) :=
  lift (crossing v) (far v) (near v)

@[simp] theorem action_generator (i : Fin (n-1)) :
    action v n (generator n i) = crossing v i := lift_generator _ _ _ _

/-- The same linear action with its scalar ambiguity made explicit. -/
def projective (n : ℕ) : ProjectiveRep (1 : GroupOn n → GroupOn n → kˣ) where
  V := ModuleCat.of k (Fin (n-1) → k)
  ρ g := (action v n g).toLinearMap
  ρ_one := by rw [map_one]; rfl
  ρ_mul g h := by
    rw [map_mul]
    change _ = (1:k) • _
    rw [one_smul]
    rfl

theorem projective_generator (i : Fin (n-1)) (x : Fin (n-1) → k) :
    (projective v n).ρ (generator n i) x = step v i x := by
  change action v n (generator n i) x = _
  rw [action_generator]
  rfl

end CatLib.ArtinBraid.Burau
