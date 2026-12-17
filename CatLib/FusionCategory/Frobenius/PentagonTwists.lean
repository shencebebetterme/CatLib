/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:16:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonSphere
public import CatLib.FusionCategory.Frobenius.CollisionTree

/-! # Computing the interval twists on a five-point diagram -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]


open ArtinBraid BraidPadding Disk Disk.Intervals
local notation "α" => A (G := G)
local notation "β" => B (G := G)
local notation "γ" => C (G := G)
local notation "δ" => D (G := G)
local notation "ρ" => R (G := G)

variable (G)
def pos (i l : ℕ) := (action G (twist (strand 5) i l))⁻¹
def loop (i l : ℕ) := (action G (wind (strand 5) i l))⁻¹

theorem pos_succ (i l : ℕ) : pos G i (l+1) = loop G i l * pos G (i+1) l := by
  rw [pos,twist,map_mul,mul_inv_rev]; rfl

theorem loop_succ (i l : ℕ) (hi : i < 4) :
    loop G i (l+1) = letters G ⟨i,hi⟩ * loop G (i+1) l * letters G ⟨i,hi⟩ := by
  rw [loop,wind,strand,dite_eq_left (by omega),map_mul,map_mul,action_gen,
    mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]; rfl

@[simp] theorem loop_zero (i : ℕ) : loop G i 0 = 1 := by rw [loop,wind,map_one,inv_one]
@[simp] theorem pos_zero (i : ℕ) : pos G i 0 = 1 := by rw [pos,twist,map_one,inv_one]

theorem loop_shift (i l : ℕ) (h : i+l < 4) :
    loop G (i+1) l = ρ⁻¹ * loop G i l * ρ := by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    have e : letters G ⟨i+1,by omega⟩ = ρ⁻¹ * letters G ⟨i,by omega⟩ * ρ := by
      have : i ≤ 2 := by omega
      interval_cases i <;> rfl
    rw [loop_succ _ _ _ (by omega),loop_succ _ i _ (by omega),e,ih _ (by omega)]
    group

theorem pos_shift (i l : ℕ) (h : i+l < 5) :
    pos G (i+1) l = ρ⁻¹ * pos G i l * ρ := by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    rw [pos_succ,pos_succ _ i,loop_shift _ i l (by omega),ih _ (by omega)]
    group

theorem pos_two : pos G 0 2 = α * α := by
  rw [pos,twist_two,strand,dite_eq_left (by decide),map_pow,action_gen,pow_two,
    mul_inv_rev,inv_inv]
  rfl

theorem pos_three : pos G 0 3 = β*α*β*α*β*α := by
  rw [pos_succ,loop_succ _ _ _ (by decide),loop_succ _ _ _ (by decide),loop_zero,
    mul_one,pos_shift _ 0 2 (by decide),pos_two]
  have e : ρ⁻¹ * (α * α) * ρ = β * β := by unfold B; group
  rw [e]
  change α * (β * β) * α * (β * β) = _
  calc
    _ = (α*β)*(β*α*β)*β := by simp only [mul_assoc]
    _ = (α*β*α)*(β*α*β) := (congrArg (fun z => (α*β)*z*β)
      (nearAB G).symm).trans (by simp only [mul_assoc])
    _ = _ := (congrArg₂ (· * ·) (nearAB G) (nearAB G).symm).trans
      (by simp only [mul_assoc])

theorem sphere : α * β * γ * δ * ρ = 1 := Equiv.ext Diagram.sphere

theorem loop_four : loop G 0 4 = 1 := by
  rw [loop_succ _ _ _ (by decide),loop_succ _ _ _ (by decide),
    loop_succ _ _ _ (by decide),loop_succ _ _ _ (by decide),loop_zero,mul_one]
  change α * (β * (γ * (δ * δ) * γ) * β) * α = 1
  simpa only [← mul_assoc] using (show α * β * γ * δ * (δ * γ * β * α) = 1 by
    rw [cycle,sphere])

theorem loop_three : loop G 1 3 = (α * α)⁻¹ := by
  have h := loop_four G
  rw [loop_succ _ _ _ (by decide)] at h
  change α * loop G 1 3 * α = 1 at h
  calc
    _ = α⁻¹ * (α * loop G 1 3 * α) * α⁻¹ := by group
    _ = _ := by rw [h,mul_inv_rev,mul_one]


variable {G} (p : Diagram G)
theorem triple_apply : pos G 0 3 p = p.conj p.d := by
  rw [pos_three]
  exact p.triple

theorem triple_apply_last : pos G 2 3 p = p.conj p.a := by
  rw [pos_shift G 1 3 (by decide),pos_shift G 0 3 (by decide)]
  simp only [Equiv.Perm.mul_apply,triple_apply]
  rfl

theorem four_last : pos G 1 4 = 1 := by
  rw [pos_succ,loop_three,inv_mul_eq_one]
  have h : pos G 2 3 = α * α := by
    apply Equiv.ext
    intro p
    rw [triple_apply_last]
    exact p.turn_square.symm
  exact h.symm

theorem four : pos G 0 4 = 1 := by
  have h := four_last (G := G)
  rw [pos_shift G 0 4 (by decide)] at h
  apply mul_left_cancel (a := ρ⁻¹)
  apply mul_right_cancel (b := ρ)
  simpa only [mul_one,inv_mul_cancel] using h

theorem five : pos G 0 5 = 1 := by rw [pos_succ,loop_four,four_last,one_mul]

/-- The entry of an interval, measured from the initial mark. -/
def entry (p : Diagram G) : ℕ → ℕ → G
  | 0,2 => p.a
  | 0,3 => p.d
  | 0,_ => 1
  | i+1,l => entry p.rot i l

theorem pos_apply (i l : ℕ) (hi : i+l ≤ 5) :
    pos G i l p = p.conj (entry p i l) := by
  induction i generalizing p with
  | zero =>
    have : l ≤ 5 := by omega
    interval_cases l
    · rw [pos_zero]; change p = p.conj 1; rw [Diagram.conj_one]
    · rw [pos_succ,loop_zero,pos_zero,one_mul]; change p = p.conj 1; rw [Diagram.conj_one]
    · rw [pos_two,entry]; exact p.turn_square
    · exact triple_apply p
    · rw [four]; change p = p.conj 1; rw [Diagram.conj_one]
    · rw [five]; change p = p.conj 1; rw [Diagram.conj_one]
  | succ i ih =>
    rw [pos_shift G i l (by omega),Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      ih _ (by omega),entry]
    rfl

end CatLib.Frobenius.Pentagon
