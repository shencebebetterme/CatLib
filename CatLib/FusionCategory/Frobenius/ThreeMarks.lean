/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:51:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SphereGroup

/-! # The ordered three-point group with the frames suppressed is trivial -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false

theorem three_outer (i : Fin (3-1)) : OuterTwist (generator 3 i ^ 2) := by
  let a : Fin (3-1) := ⟨0,by decide⟩
  let b : Fin (3-1) := ⟨1,by decide⟩
  have hb : OuterTwist (generator 3 b ^ 2) := by
    have h := OuterTwist.complement 2
    simp only [fullTwist,around,map_one,mul_one,one_mul,map_mul,addStrand_generator] at h
    rw [pow_two]
    exact h
  have he : i = a ∨ i = b := by simp only [a,b,Fin.ext_iff]; omega
  rcases he with e|e <;> subst i
  · have eq : (generator 3 b * generator 3 a) * generator 3 b =
        generator 3 a * (generator 3 b * generator 3 a) := by
      have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation 3 r})
        (x := FreeGroup.of a * FreeGroup.of b * FreeGroup.of a)
        (y := FreeGroup.of b * FreeGroup.of a * FreeGroup.of b)
        (Relation.adjacent a b rfl)
      simpa only [generator,PresentedGroup.of,map_mul,mul_assoc] using h.symm
    have h := hb.conjugate (generator 3 b * generator 3 a)
    rw [← conj_pow,eq,mul_inv_cancel_right] at h
    exact h
  · exact hb

instance ordered_three (r : ℕ) : Subsingleton (Ordered r 3) := by
  apply QuotientGroup.subsingleton_iff.mpr
  let L := (endpointPerm 3).ker
  have h : L ≤ (relations r L).map L.subtype := by
    change (endpointPerm 3).ker ≤ _
    rw [pure_eq,Subgroup.normalClosure,Subgroup.closure_le]
    intro g hg
    obtain ⟨_,⟨i,rfl⟩,hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨a,rfl⟩ := isConj_iff.mp hconj
    have ht := (three_outer i).conjugate a
    exact ⟨⟨_,ht.disk.pure⟩,kill_outer r L _ ht,rfl⟩
  apply top_unique
  intro b _
  obtain ⟨a,ha,e⟩ := h b.property
  exact (show a = b from Subtype.ext e) ▸ ha

end CatLib.Frobenius.Sphere
