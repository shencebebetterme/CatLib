/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:00:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfileFactor
public import CatLib.FusionCategory.Frobenius.ScalarCommutator
public import CatLib.FusionCategory.Frobenius.StrandDescent

/-! # The color stabilizer preserves the active prefix -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : k ≤ n) (ρ : Representation ℂ (stabilizer w) V)
    (tail : Tail ρ k) (active : Active ρ k)

include h tail active

theorem retains (g : stabilizer w) (i : Fin n) (hi : i.val < k) :
    (endpointPerm n g.val i).val < k := by
  by_contra outside
  let p := (first h).act g.val⁻¹
  have e : p.count (i.val+1) = p.count i := by
    have bit : p.bit i = 0 := by
      rw [bit,dite_eq_left i.isLt]
      change (first h).entry ((endpointPerm n g.val⁻¹).symm i) = 0
      rw [map_inv]
      change (if (endpointPerm n g.val i).val < k then 1 else 0 : ℕ) = 0
      exact ite_eq_right outside
    rw [next,bit,Nat.add_zero]
  apply active i hi
  intro t ht
  let a := arc w t i
  let b := arc w t (i.val+1)
  have da : DiskTwist a.val := arc_disk ht i.isLt.le
  have db : DiskTwist b.val := arc_disk ht i.isLt
  have cut : p.cut a.val = p.cut b.val := by
    unfold a b
    rw [cut_arc _ (colors h w) ht i.isLt.le,cut_arc _ (colors h w) ht i.isLt,e]
  have comp : (first h).cut (g*a*g⁻¹).val = (first h).cut (g*b*g⁻¹).val := by
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,cut_conj _ da.pure,cut_conj _ db.pure]
    rw [show (first h).act g.val⁻¹ = p from rfl,cut]
  have q := agree h ρ tail (a := g*a*g⁻¹) (b := g*b*g⁻¹)
    (da.conjugate g.val).pure (db.conjugate g.val).pure comp
  rw [map_mul,map_mul,map_mul,map_mul] at q
  exact mul_left_cancel (mul_right_cancel q)

theorem preserved : Preserved h w := by
  intro g
  apply Mask.ext
  intro i
  let j := (endpointPerm n g.val).symm i
  have e : j.val < k ↔ i.val < k := by
    constructor
    · intro a
      simpa [j] using retains h ρ tail active g j a
    intro a
    have t := retains h ρ tail active g⁻¹ i a
    rw [Subgroup.coe_inv,map_inv] at t
    exact t
  change (if j.val < k then 1 else 0 : ℕ) = if i.val < k then 1 else 0
  simp only [e]

omit h tail active in
def split (h : k ≤ n) (w : Fin n → I) (a : Preserved h w) :
    StrandDescent.Split w (colors h w) where
  p := Mask.project h w a
  s := sectionMap h w
  section_eq := retract h w a
  send_disk _ hg := ⟨_,cut_disk (first h) hg,1,(pow_one _).symm⟩

theorem kernel [FiniteDimensional ℂ V] (irr : (ordered ρ).IsIrreducible)
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ)
    (g : stabilizer w) (hg : Mask.project h w (preserved h ρ tail active) g = 1) :
    Scalar (ρ g) := by
  apply scalar_kernel_of_pure ρ (perm w) _ irr prime inf _ g hg
  intro t e a
  apply (projective_one ρ).mp
  rw [← map_one (projectiveAction ρ)]
  apply agree h ρ tail e (Pure w).one_mem
  exact (show (first h).cut t.val = 1 from congrArg Subtype.val a).trans (cut_one _).symm

end CatLib.Frobenius.External.Profile
