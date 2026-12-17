/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:14:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TailMotion

/-! # Commutation of the discarded strands with the retained section

Every element in the kernel has the same permutation as a braid
supported entirely on the discarded strands. The remaining factor
is pure and projectively trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Mask
  RankOneUpdate OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : k ≤ n) (ρ : Representation ℂ (stabilizer w) V)
    (tail : Tail ρ k) (keep : Preserved h w)

include tail in
theorem pure_kernel (g : stabilizer w) (pg : perm w g = 1) (hg : Mask.project h w keep g = 1) :
    Scalar (ρ g) := by
  apply (projective_one ρ).mp
  rw [← map_one (projectiveAction ρ)]
  apply agree h ρ tail pg (Pure w).one_mem
  exact (show (first h).cut g.val = 1 from congrArg Subtype.val hg).trans (cut_one _).symm

include tail in
theorem commute_kernel (g : stabilizer w) (hg : Mask.project h w keep g = 1)
    (y : stabilizer (colors h w)) : Commute (ρ g) (ρ (sectionMap h w y)) := by
  have fix (i : Fin n) (hi : i.val < k) : endpointPerm n g.val i = i := by
    have e := index_first h (keep g) ⟨i.val,hi⟩
    rw [show (first h).cut g.val = 1 from congrArg Subtype.val hg,map_one] at e
    exact e.symm
  obtain ⟨b,hb,c,t⟩ := tail_lift h (endpointPerm n g.val) fix
  let z : stabilizer w := ⟨b,by
    change w ∘ endpointPerm n b = w
    rw [hb]; exact g.property⟩
  have pz : Mask.project h w keep z = 1 := Subtype.ext c
  have ez : perm w z = perm w g := hb
  have cz : Commute z (sectionMap h w y) := Subtype.ext (t y.val).eq
  obtain ⟨a,e⟩ := pure_kernel h ρ tail keep (g*z⁻¹)
    (by rw [map_mul,map_inv,ez,mul_inv_cancel]) (by rw [map_mul,map_inv,hg,pz,inv_one,mul_one])
  have eq : ρ g = a • ρ z := by
    rw [← inv_mul_cancel_right g z,map_mul,e,smul_mul_assoc,one_mul]
  rw [eq]
  exact (cz.map ρ).smul_left _

end CatLib.Frobenius.External.Profile
