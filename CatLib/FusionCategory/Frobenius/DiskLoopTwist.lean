/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:23:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskCycle

/-! # Each endpoint loop is a disk twist -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n m l j : ℕ}

def rotation : (n : ℕ) → GroupOn n
  | 0 => 1
  | n+1 => cycle n

theorem rotation_power (i : Fin (n-1)) (k : ℕ) (hi : i.val+k+1 < n) :
    rotation n ^ k * generator n i =
    generator n ⟨i.val+k,by omega⟩ * rotation n ^ k := by
  cases n with
  | zero => omega
  | succ n => exact cycle_power i k (by omega)

theorem front_twist (m : ℕ) {g : GroupOn n} (h : DiskTwist g) :
    DiskTwist (front n m g) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.add

/-- The embedding whose generator indices are unchanged differs from
right padding by a conjugation, regardless of the chosen length equality. -/
theorem back_twist_aux (n m l : ℕ) (e : l = m+n) (φ : GroupOn m →* GroupOn l)
    (hφ : ∀ i, φ (generator m i) = generator l ⟨i.val,by omega⟩)
    {g : GroupOn m} (hg : DiskTwist g) : DiskTwist (φ g) := by
  subst l
  let a := rotation (m+n) ^ n
  have eq : φ = (MulAut.conj a⁻¹).toMonoidHom.comp (front m n) := by
    apply PresentedGroup.ext
    intro i
    change φ (generator m i) = a⁻¹ * front m n (generator m i) * a⁻¹⁻¹
    rw [hφ,front_generator,inv_inv,mul_assoc]
    have h := rotation_power (n := m+n) ⟨i.val,by omega⟩ n (by simp only; omega)
    change a * generator (m+n) ⟨i.val,by omega⟩ =
      generator (m+n) ⟨i.val+n,by omega⟩ * a at h
    rw [← h,inv_mul_cancel_left]
  rw [eq]
  exact (front_twist n hg).conjugate a⁻¹

theorem back_twist (n : ℕ) {g : GroupOn m} (h : DiskTwist g) :
    DiskTwist (back n m g) :=
  back_twist_aux n m (n+m) (Nat.add_comm _ _) _ (back_generator _ _) h

theorem last_twist (h : m ≤ n) : DiskTwist (lastFull m n) := by
  obtain ⟨p,rfl⟩ : ∃ p, n = p+m := ⟨n-m,by omega⟩
  rw [lastFull_eq]
  exact back_twist _ (.full _)

theorem zero_twist (n m l j : ℕ) : DiskTwist (loopZero n m l j) :=
  front_twist j (last_twist (by omega))

theorem one_twist (n m l j : ℕ) : DiskTwist (loopOne n m l j) :=
  front_twist j (front_twist l (.full _))

end CatLib.Frobenius.Disk
