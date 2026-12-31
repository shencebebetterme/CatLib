/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:52:29 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PrincipalLog

/-! # The first difference of a character from its logarithm
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open IsUltrametricDist
variable {ℓ : ℕ} [pr : Fact ℓ.Prime]
local notation "K" => PadicAlgCl ℓ
local notation "d" => ‖(ℓ : K)‖

theorem Principal.transfer {x : ℕ → PadicAlgCl ℓ} {z : PadicAlgCl ℓ}
    (h : ∀ n, Principal (x n))
    (t : Tendsto (fun n => logarithm (x n) / (ℓ:K)^n) atTop (𝓝 z)) :
    Tendsto (fun n => (x n - 1) / (ℓ:K)^n) atTop (𝓝 z) := by
  let a (n : ℕ) := logarithm (x n) / (ℓ:K)^n
  let b (n : ℕ) := (x n - 1) / (ℓ:K)^n
  have van : Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
    have ds : Tendsto (fun n : ℕ => d^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ell_lt
    have sc : Tendsto (fun n : ℕ => ‖a n‖^2 * d^n/d) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_div] using (((t.norm.pow 2).mul ds).div_const d)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ sc
    intro n
    dsimp only [a,b]
    rw [← sub_div,norm_div,norm_pow,norm_div,norm_pow,(h n).size]
    refine (div_le_div_of_nonneg_right (h n).quadratic (by positivity)).trans_eq ?_
    have dp : 0 < d := ell_pos
    field_simp
  simpa only [a,b,sub_sub_cancel,sub_zero] using t.sub van

variable (κ : ℂ ≃+* PadicAlgCl ℓ)

def Near (x : ℂ) := Principal (κ x)

def coord (x : ℂ) := κ.symm (logarithm (κ x))

theorem coord_κ (x : ℂ) : κ (coord κ x) = logarithm (κ x) := κ.apply_symm_apply _

variable {κ} {x y : ℂ}

theorem near_one : Near κ 1 := by rw [Near,map_one]; exact principal_one

theorem Near.ne (h : Near κ x) : x ≠ 0 := by
  intro e
  exact Principal.ne h (by rw [e,map_zero])

theorem Near.mul (h : Near κ x) (j : Near κ y) : Near κ (x*y) := by
  rw [Near,map_mul]
  exact Principal.mul h j

theorem Near.div (h : Near κ x) (j : Near κ y) : Near κ (x/y) := by
  rw [Near,map_div₀]
  exact Principal.div h j

theorem Near.pow (h : Near κ x) (n : ℕ) : Near κ (x^n) := by
  rw [Near,map_pow]
  exact Principal.pow h n

theorem Near.add (h : Near κ x) (j : Near κ y) :
    coord κ (x*y) = coord κ x + coord κ y := by
  rw [coord,coord,coord,map_mul,Principal.additive h j,map_add]

theorem Near.sub (h : Near κ x) (j : Near κ y) :
    coord κ (x/y) = coord κ x - coord κ y := by
  rw [coord,coord,coord,map_div₀,Principal.subtractive h j,map_sub]

theorem Near.unique (h : Near κ x) (j : Near κ y) :
    coord κ x = coord κ y ↔ x = y := by
  rw [coord,coord,κ.symm.injective.eq_iff,Principal.inj h j,κ.injective.eq_iff]

theorem coord_one : coord κ 1 = 0 := by
  have h := (near_one (κ := κ)).sub near_one
  rwa [div_one,sub_self] at h

theorem Near.pow_coord (h : Near κ x) (n : ℕ) :
    coord κ (x^n) = n • coord κ x := by
  induction n with
  | zero => rw [pow_zero,coord_one,zero_smul]
  | succ n ih => rw [pow_succ,(h.pow n).add h,ih,succ_nsmul]

theorem Near.pow_injective (h : Near κ x) (j : Near κ y) {m : ℕ} (hm : 0 < m)
    (e : x^m = y^m) : x = y := by
  have a := congrArg (coord κ) e
  rw [h.pow_coord,j.pow_coord,nsmul_eq_mul,nsmul_eq_mul] at a
  exact (h.unique j).mp (mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0) a)

end CatLib.Frobenius.Growth.Torus
