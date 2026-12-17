/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:53:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourDeletion

/-! # Images of the interval twists after forgetting one point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open ArtinBraid BraidPadding Three Disk Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "z" => fullTwist 3
local notation "s" => generator 4

def table (x : GroupOn 3) (t : Fin 4 → GroupOn 3) : Sheet → GroupOn 3
  | none => x
  | some i => t i

theorem act_inv (g : GroupOn 4) (j : Sheet) : act g (act g⁻¹ j) = j := by
  rw [← act_mul,mul_inv_cancel,act_pure (map_one _)]

theorem cut_inv (g : GroupOn 4) (j : Sheet) : cut g⁻¹ j = (cut g (act g⁻¹ j))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← cut_mul,mul_inv_cancel,cut_one]

theorem cut_conj {h : GroupOn 4} (pure : endpointPerm 4 h = 1) (g : GroupOn 4) (j : Sheet) :
    cut (g*h*g⁻¹) j = cut g (act g⁻¹ j) * cut h (act g⁻¹ j) * (cut g (act g⁻¹ j))⁻¹ := by
  rw [cut_mul,cut_mul,act_pure pure,cut_inv]

private theorem triple (i : ℕ) (hi : i ≤ 1) :
    twist (strand 4) i 3 = (s ⟨i+1,by omega⟩ ^ 2 * s ⟨i,by omega⟩)^2 := by
  rw [twist,twist_two,wind,wind,wind]
  simp only [strand,dite_eq_left (show i+1+1 < 4 by omega),dite_eq_left (show i+1 < 4 by omega),
    mul_one,pow_two,mul_assoc]

theorem cut_A (j : Sheet) : cut (twist (strand 4) 0 2) j = table (b^2) ![1,1,b^2,b^2] j := by
  rw [twist_two]
  change cut (s 0 ^ 2) j = _
  simp only [pow_two,cut_mul,cut_gen,pos]
  cases j with
  | none => rfl
  | some i => fin_cases i <;> rfl

theorem cut_B (j : Sheet) : cut (twist (strand 4) 1 2) j = table (a^2) ![b^2,1,1,a^2] j := by
  rw [twist_two]
  change cut (s 1 ^ 2) j = _
  simp only [pow_two,cut_mul,cut_gen,pos]
  cases j with
  | none => rfl
  | some i => fin_cases i <;> rfl

theorem cut_C (j : Sheet) : cut (twist (strand 4) 2 2) j = table (b^2) ![a^2,a^2,1,1] j := by
  rw [twist_two]
  change cut (s 2 ^ 2) j = _
  simp only [pow_two,cut_mul,cut_gen,pos]
  cases j with
  | none => rfl
  | some i => fin_cases i <;> rfl

theorem cut_D (j : Sheet) : cut (twist (strand 4) 0 3) j = table z ![b^2,b^2,b^2,z] j := by
  rw [triple 0 (by decide)]
  change cut ((s 1 ^ 2 * s 0)^2) j = _
  simp only [pow_two,cut_mul,act_mul,cut_gen,pos]
  cases j with
  | none => exact central_square
  | some i =>
    fin_cases i
    · change (b*b*1) * (1*1*1) = b*b
      simp
    · change (1*1*1) * (b*b*1) = b*b
      simp
    · change (1*1*b) * (1*1*b) = b*b
      simp
    exact central_square

theorem flip_full : (b^2*a)^2 = z := by
  rw [← half_full]
  calc
    _ = b * (b*a*b) * b * a := by simp only [pow_two,mul_assoc]
    _ = (b*a*b)*(a*b*a) := by nth_rw 1 [← braid]; simp only [mul_assoc]
    _ = _ := by rw [← braid,pow_two]

theorem cut_E (j : Sheet) : cut (twist (strand 4) 1 3) j = table z ![z,a^2,a^2,a^2] j := by
  rw [triple 1 (by decide)]
  change cut ((s 2 ^ 2 * s 1)^2) j = _
  simp only [pow_two,cut_mul,act_mul,cut_gen,pos]
  cases j with
  | none => exact flip_full
  | some i =>
    fin_cases i
    · exact central_square
    · change (1*1*1) * (a*a*1) = a*a
      simp
    · change (a*a*1) * (1*1*1) = a*a
      simp
    · change (1*1*a) * (1*1*a) = a*a
      simp

theorem cut_full (j : Sheet) : cut (fullTwist 4) j = table (z^2) ![z,z,z,z] j := by
  have e : fullTwist 4 = twist (strand 4) 1 3 * (s 0 * (s 1 * (s 2 * s 2) * s 1) * s 0) := by
    rw [fullTwist,← full_interval 3,addStrand_interval _ _ (by decide)]
    simp only [around,map_mul,addStrand_generator,map_one,mul_one]
    rfl
  rw [e,cut_mul,cut_E]
  simp only [cut_mul,act_mul,cut_gen,pos]
  cases j with
  | none =>
    change z * (b * (a * (b * b) * a) * b) = z^2
    rw [pow_two]
    apply congrArg (z * ·)
    rw [← half_full,braid]
    simp only [pow_two,mul_assoc]
  | some i =>
    fin_cases i
    · change z * (1 * (1 * (1 * 1) * 1) * 1) = z
      simp
    · change a^2 * (1 * (b * (a * a) * b) * 1) = z
      simp [← central_square,pow_two,mul_assoc]
    · change a^2 * (b * (1 * (a * a) * 1) * b) = z
      simp [← central_square,pow_two,mul_assoc]
    · change a^2 * (b * (a * (1 * 1) * a) * b) = z
      simp [← central_square,pow_two,mul_assoc]

theorem cut_disk {g : GroupOn 4} (h : DiskTwist g) (j : Sheet) :
    ∃ y : GroupOn 3, DiskTwist y ∧ ∃ m : ℕ, cut g j = y^m := by
  obtain ⟨m,t,hm,rfl⟩ := disk_collision h
  have p := interval_twist 4 (4-m) m (by omega)
  rw [cut_conj p.pure]
  suffices ∃ y : GroupOn 3, DiskTwist y ∧ ∃ l : ℕ, cut (twist (strand 4) (4-m) m) (act t⁻¹ j) = y^l by
    obtain ⟨y,hy,l,e⟩ := this
    exact ⟨_,hy.conjugate (cut t (act t⁻¹ j)),l,by rw [e,conj_pow]⟩
  generalize act t⁻¹ j = k
  have ha : DiskTwist (a^2) := by
    have r := interval_twist 3 1 2 (by decide)
    rw [twist_two] at r
    exact r
  have hb : DiskTwist (b^2) := by
    have r := interval_twist 3 0 2 (by decide)
    rw [twist_two] at r
    exact r
  have one : ∃ y : GroupOn 3, DiskTwist y ∧ ∃ l : ℕ, 1 = y^l :=
    ⟨_,ha,0,(pow_zero _).symm⟩
  have hit (y : GroupOn 3) (hy : DiskTwist y) :
      ∃ x : GroupOn 3, DiskTwist x ∧ ∃ l : ℕ, y = x^l := ⟨y,hy,1,(pow_one _).symm⟩
  interval_cases m
  · rw [twist,cut_one]; exact one
  · rw [twist_one,cut_one]; exact one
  · rw [cut_C]
    cases k with
    | none => exact hit _ hb
    | some i => fin_cases i <;> first | exact hit _ ha | exact one
  · rw [cut_E]
    cases k with
    | none => exact hit _ (.full _)
    | some i => fin_cases i <;> first | exact hit _ ha | exact hit _ (.full _)
  rw [Nat.sub_self,full_interval,cut_full]
  cases k with
  | none => exact ⟨_,.full 3,2,rfl⟩
  | some i => fin_cases i <;> exact hit _ (.full _)

theorem cut_pure {g : GroupOn 4} (h : endpointPerm 4 g = 1) (j : Sheet) :
    endpointPerm 3 (cut g j) = 1 := by
  have hg : g ∈ intervals 4 0 ∅ := by rw [← pure_intervals]; exact h
  clear h
  induction hg using Subgroup.closure_induction generalizing j with
  | mem x hx =>
    rcases hx with e|⟨i,l,_,hl,rfl⟩
    · exact e.elim
    obtain ⟨y,hy,m,e⟩ := cut_disk (interval_twist 4 i l hl) j
    rw [e,map_pow,hy.pure,one_pow]
  | one => rw [cut_one,map_one]
  | mul x y _ _ hx hy => rw [cut_mul,map_mul,hx,hy,mul_one]
  | inv x _ hx => rw [cut_inv,map_inv,hx,inv_one]

end CatLib.Frobenius.External.Forget
