/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:49:14 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Negative
public import CatLib.Models.RankFive.Tables

/-!
# The row vanishing on the moving pair

Vanishing forces the fixed dimension to be two. Divisibility of the two
coordinates of the global dimension and the negative-sector calculation
then give a positive multiple of six. Compare S. Palcoux, *Grothendieck
rings of complex fusion categories: rank 5*, hexagon:2611.00986v3, §10, p. 20.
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

theorem zero_profile (h : q.u = 0) :
    q.v = -1 ∧ q.f = 3 ∧ (P).m = 1 ∧ (P).r = 0 ∧ (P).l = 1 := by
  obtain ⟨a,b,c⟩ := q.products
  rw [h] at a b
  have u : ((P).m : ℤ) * q.v = -1 := by linarith
  have m : (P).m = 1 := by
    have dv : ((P).m : ℤ) ∣ 1 := ⟨-q.v,by linarith⟩
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity) dv
  rw [m] at u
  have v : q.v = -1 := by push_cast at u; linarith
  have f3 : q.f = 3 := by norm_num [f,h,v]
  rw [v] at b
  rw [v,h] at c
  have r : ((P).r : ℤ) = 0 := by linarith
  have l : ((P).l : ℤ) = 1 := by linarith
  exact ⟨v,f3,m,by exact_mod_cast r,by exact_mod_cast l⟩

theorem zero_dimensions (h : q.u = 0) :
    o.z = 2 ∧ q.otherZ = 2 ∧ o.w^2 = 3 + ((P).n : ℝ) * o.w ∧
      D = 12 + 2 * ((P).n : ℝ) * o.w := by
  obtain ⟨v,_,m,_,_⟩ := q.zero_profile h
  have a := q.orth
  have b := q.other_orth
  rw [h,v] at a b
  push_cast at a b
  have z : o.z = 2 := by linarith
  have w := o.products.xx
  rw [z,m,Nat.cast_one] at w
  refine ⟨z,by linarith,by linarith,?_⟩
  rw [o.total]
  change 2 + o.z^2 + 2*o.w^2 = _
  rw [z]
  linarith

theorem zero_parameter (pu : IsPseudoUnitary C) (h : q.u = 0) :
    (P).a = (P).b ∧ ((P).n = 6 ∨ 12 ≤ (P).n) := by
  obtain ⟨z,_,w,mass⟩ := q.zero_dimensions h
  have n3 : 3 ∣ (P).n := by
    have d := (q.divides_coordinates pu (s := 2) (t := 0) (a := 12)
      (b := 2 * (P).n) (by simpa using z) (by simpa using mass)).2
    rw [(q.zero_profile h).2.1] at d
    omega
  have t := q.balanced_of_three pu n3 z w
  have eq : (P).a = (P).b := by unfold Parameters.t at t; omega
  have nz : (P).n ≠ 0 := by
    intro e
    rw [e] at mass
    have k := q.move
    simp [mass,map_ofNat] at k
  refine ⟨eq,?_⟩
  unfold Parameters.n at *
  omega

private theorem izumi_table (p : Parameters)
    (h : p.a = 3 ∧ p.b = 3 ∧ p.m = 1 ∧ p.r = 0 ∧ p.l = 1 ∧ p.dualSwap = false) :
    p.table = table .izumiEquivariantization := by
  rcases p with ⟨a,b,m,r,l,s,q⟩
  change a = 3 ∧ b = 3 ∧ m = 1 ∧ r = 0 ∧ l = 1 ∧ s = false at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  funext i j k
  revert i j k
  rw [show q = (fun _ => rfl) from Subsingleton.elim _ _]
  decide +kernel

theorem izumi_rule (pu : IsPseudoUnitary C) (h : q.u = 0)
    (small : (P).n < 12) (sd : (P).dualSwap = false) :
    Relabels (categoryRule ℂ C) (table .izumiEquivariantization) := by
  obtain ⟨_,_,m,r,l⟩ := q.zero_profile h
  obtain ⟨eq,n⟩ := q.zero_parameter pu h
  unfold Parameters.n at n small
  rw [← izumi_table (P) ⟨by omega,by omega,m,r,l,sd⟩]
  exact o.relabels

end CatLib.RankFive.InvolutionOrbit.Orbit
