/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:53:40 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.LogarithmicStep

/-! # Differences on an arithmetic orbit

The limit along steps of length ℓ to the mth power obeys the product
rule. The corresponding logarithmic derivative has additive values.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

abbrev Samples := ℕ → ℂ

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "K" => PadicAlgCl ℓ

def Slope (κ : ℂ ≃+* PadicAlgCl ℓ) (u v : Samples) : Prop :=
  ∀ i : ℕ, Tendsto (fun m : ℕ => (κ (u (i+ℓ^m)) - κ (u i)) / (ℓ:K)^m) atTop (𝓝 (κ (v i)))

def monomial (a : ℂ) : Samples := fun j => a^j
def times : Samples := fun j => j

namespace Slope

variable {u v w z : Samples}

theorem unique (h : Slope κ u v) (h' : Slope κ u w) : v = w :=
  funext fun j => κ.injective (tendsto_nhds_unique (h j) (h' j))

theorem constant (a : ℂ) : Slope κ (fun _ => a) 0 := by
  intro j
  simp

theorem zero : Slope κ 0 0 := constant 0
theorem one : Slope κ 1 0 := constant 1

theorem value (h : Slope κ u v) (j : ℕ) :
    Tendsto (fun m : ℕ => κ (u (j+ℓ^m))) atTop (𝓝 (κ (u j))) := by
  have t := ((h j).mul (ell_zero (ℓ := ℓ))).add_const (κ (u j))
  rw [mul_zero,zero_add] at t
  exact t.congr fun m => by rw [div_mul_cancel₀ _ (pow_ne_zero _ ell_ne),sub_add_cancel]

theorem add (a : Slope κ u v) (b : Slope κ w z) : Slope κ (u+w) (v+z) := by
  intro j
  simp only [Pi.add_apply,map_add]
  exact ((a j).add (b j)).congr fun m => by
    ring

theorem sub (a : Slope κ u v) (b : Slope κ w z) : Slope κ (u-w) (v-z) := by
  intro j
  simp only [Pi.sub_apply,map_sub]
  exact ((a j).sub (b j)).congr fun m => by
    ring

theorem mul (a : Slope κ u v) (b : Slope κ w z) : Slope κ (u*w) (v*w+u*z) := by
  intro j
  simp only [Pi.add_apply,Pi.mul_apply,map_add,map_mul]
  exact (((a j).mul (b.value j)).add ((b j).const_mul (κ (u j)))).congr fun m => by ring

theorem smul (a : Slope κ u v) (c : ℂ) : Slope κ (c • u) (c • v) := by
  simpa only [zero_mul,zero_add,Pi.smul_def,Pi.mul_def,smul_eq_mul] using (constant c).mul a

theorem sum {I : Type*} (s : Finset I) {f g : I → Samples}
    (h : ∀ i ∈ s, Slope κ (f i) (g i)) : Slope κ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (κ := κ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem time : Slope κ times 1 := by
  intro j
  simpa only [times,Pi.one_apply,map_one,Nat.cast_add,Nat.cast_pow,map_add,map_pow,map_natCast,
    add_sub_cancel_left,div_self (pow_ne_zero _ ell_ne)] using
    (tendsto_const_nhds (x := (1:K)) (f := (atTop : Filter ℕ)))

theorem geometric {x : ℂ} (h : Near κ x) : Slope κ (monomial x) (coord κ x • monomial x) := by
  intro j
  simp only [monomial,Pi.smul_apply,smul_eq_mul,map_mul,coord_κ]
  refine ((Principal.limit h).mul_const (κ (x^j))).congr fun m => ?_
  simp only [approximation,pow_add,map_mul,map_pow]
  ring

theorem of_log (h : ∀ j, Near κ (u j)) (t : Slope κ (fun j => coord κ (u j)) v) :
    Slope κ u (u*v) := by
  intro j
  let a (m : ℕ) := u (j+ℓ^m)/u j
  have k (m) : Principal (κ (a m)) := (h _).div (h _)
  have e : Tendsto (fun m => logarithm (κ (a m)) / (ℓ:K)^m) atTop (𝓝 (κ (v j))) := by
    refine (t j).congr fun m => ?_
    rw [← map_sub,← (h _).sub (h _),coord_κ]
  rw [Pi.mul_apply,map_mul]
  refine ((Principal.transfer k e).const_mul (κ (u j))).congr fun m => ?_
  have nz : κ (u j) ≠ 0 := (map_ne_zero_iff _ κ.injective).mpr (h j).ne
  dsimp only [a]
  rw [map_div₀,div_sub_one nz]
  field_simp
end Slope

end CatLib.Frobenius.Growth.Torus
