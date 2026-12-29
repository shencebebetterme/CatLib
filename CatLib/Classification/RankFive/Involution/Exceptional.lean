/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:06:19 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Small
public import CatLib.Models.RankFive.Tables

/-!
# Rational rows of codegree five and eight

For these rows the fixed and moving labels have character values
`-j u` and `u`, where `u` is a sign and `j ∈ {1,2}`. The complementary
integer `k = 2 / j` expresses the fixed dimension in terms of the moving
one. Divisibility in the dimension lattice gives one small possibility
for each case. Compare S. Palcoux, *Grothendieck rings of complex fusion
categories: rank 5*, hexagon:2611.00986v3, §10, p. 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit.Orbit
open CategoryTheory FusionTable
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {o : InvolutionOrbit C} (q : Orbit o)
local notation "D" => fusionGlobalFPDim (C := C) ℂ
set_option quotPrecheck false
local notation "P" => o.parameters

section Small
variable (j k : ℕ) (jk : j = 1 ∧ k = 2 ∨ j = 2 ∧ k = 1)
    (u : q.u = 1 ∨ q.u = -1) (v : q.v = -(j : ℤ) * q.u)
include jk u v

theorem small_values :
    q.f = 4+j^2 ∧ (P).n = j*(P).m ∧ o.z = k * (o.w + q.u) ∧
      o.w^2 = 1 + (P).m * (3 * o.w + k*q.u) := by
  have f : q.f = 4 + j^2 := by
    rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases u with h | h <;> norm_num [f,v,h]
  have n : (P).n = j*(P).m := by
    have eq := q.products.xx
    rw [v] at eq
    rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases u with h | h <;> rw [h] at eq <;> norm_num at eq ⊢ <;> omega
  have z : o.z = k * (o.w + q.u) := by
    have eq := q.orth
    rw [v] at eq
    rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases u with h | h <;> rw [h] at eq ⊢ <;> norm_num at eq ⊢ <;> linarith
  refine ⟨f,n,z,?_⟩
  rw [o.products.xx,n,z]
  rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast <;> ring

theorem small_alternatives (pu : IsPseudoUnitary C) :
    (q.u = -1 ∧ (P).m = j) ∨ 320 < D := by
  obtain ⟨f,_,z,w⟩ := q.small_values j k jk u v
  have mass : D = ((k : ℝ)^2+2)*(2+k*(P).m*q.u) +
      (((k : ℝ)^2+2)*3*(P).m+2*(k : ℝ)^2*q.u)*o.w := by
    rw [o.total]
    change 2 + o.z^2 + 2*o.w^2 = _
    rw [z]
    have h : (q.u : ℝ)^2 = 1 := by rcases u with h|h <;> norm_num [h]
    linear_combination (k : ℝ)^2*h + ((k : ℝ)^2+2)*w
  have div := (q.divides_coordinates pu (s := k*q.u) (t := k)
    (a := ((k : ℤ)^2+2)*(2+(k : ℤ)*(P).m*q.u)) (b := ((k : ℤ)^2+2)*3*(P).m+2*(k : ℤ)^2*q.u)
    (by push_cast; rw [z]; ring) (by push_cast; exact mass)).2
  by_cases hm : (P).m < 4
  · rw [f] at div
    left
    rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at div <;> omega
  have four : (4 : ℝ) ≤ (P).m := by exact_mod_cast not_lt.mp hm
  have one : 1 < o.w := o.moving_large
  have lo : (-1 : ℝ) ≤ q.u := by exact_mod_cast (show -1 ≤ q.u by omega)
  have two : (-2 : ℝ) ≤ k * q.u := by
    rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> linarith
  have big : 11 < o.w := by
    have le : 12 * o.w - 7 ≤ o.w^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr four) (show 0 ≤ 3*o.w + k*q.u by linarith)]
    by_contra! h
    nlinarith
  have large : 10 < o.z := by
    rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at z <;> linarith
  right
  rw [o.total]
  change 320 < 2 + o.z^2 + 2*o.w^2
  nlinarith

end Small

private theorem adjoint_table (p : Parameters)
    (h : p.n = 1 ∧ p.m = 1 ∧ p.r = 1 ∧ p.l = 1) :
    Relabels p.table (table .adjointSU2Level8) := by
  have self : p.dualSwap = false := by
    by_contra! ne
    have e := p.symmetric (by simpa using ne)
    unfold Parameters.n at h
    omega
  rcases p with ⟨a,b,m,r,l,s,q⟩
  change s = false at self
  subst s
  change a + b = 1 ∧ m = 1 ∧ r = 1 ∧ l = 1 at h
  rcases h with ⟨ab,rfl,rfl,rfl⟩
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show q = (fun h => by contradiction) from Subsingleton.elim _ _]
    exact ⟨(Equiv.swap 3 4).trans (Equiv.swap 1 4),by decide +kernel⟩
  · rw [show q = (fun h => by contradiction) from Subsingleton.elim _ _]
    exact ⟨Equiv.swap 1 4,by decide +kernel⟩

theorem adjoint_rule (u : q.u = -1) (v : q.v = -q.u) (m : (P).m = 1) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) := by
  obtain ⟨_,n,_,_⟩ := q.small_values 1 2 (.inl ⟨rfl,rfl⟩) (.inr u) (by simpa using v)
  obtain ⟨_,b,c⟩ := q.products
  rw [v,u,m] at b
  rw [v,u] at c
  norm_num at b c
  exact o.relabels.trans
    (adjoint_table (P) ⟨by simpa [m] using n,m,by omega,by omega⟩)

/-- The exceptional solution would have reciprocal moving dimensions
and norm of the global dimension equal to 256. -/
theorem exceptional (u : q.u = -1) (v : q.v = -2*q.u) (m : (P).m = 2) :
    o.z = o.w - 1 ∧ q.otherZ = q.otherW - 1 ∧ D = 16 * o.w ∧
      q.otherD = 16 * q.otherW ∧ D * q.otherD = 256 := by
  obtain ⟨_,_,z,w⟩ := q.small_values 2 1 (.inr ⟨rfl,rfl⟩) (.inr u) (by simpa using v)
  rw [u,m] at w
  rw [u] at z
  norm_num at w z
  have z' : o.z = o.w - 1 := by linarith
  have d : D = 16 * o.w := by
    rw [o.total]
    change 2 + o.z^2 + 2*o.w^2 = _
    rw [z']
    linear_combination 3*w
  have Z : q.otherZ = q.otherW - 1 := by
    apply Complex.ofReal_injective
    rw [q.cast_otherZ,z',Complex.ofReal_sub,Complex.ofReal_sub,q.cast_otherW,
      Complex.ofReal_one,map_sub,map_one]
  have D' : q.otherD = 16 * q.otherW := by
    apply Complex.ofReal_injective
    rw [q.cast_otherD,d]
    push_cast
    rw [q.cast_otherW,map_mul,map_ofNat]
  have p := q.pair_orth
  rw [Z,z'] at p
  have prod : o.w * q.otherW = 1 := by
    have g : 1 < o.w := o.moving_large
    apply mul_left_cancel₀ (show 3 * o.w - 1 ≠ 0 by linarith)
    linear_combination o.w * p + w
  refine ⟨z',Z,d,D',?_⟩
  rw [d,D']
  linear_combination 256 * prod

end CatLib.RankFive.InvolutionOrbit.Orbit
