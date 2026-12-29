/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:29:05 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Rotation
public import CatLib.Classification.Pointed.Klein

/-! # The two invariant associator classes of the four-group

Multiplying the three translates of a representative with equal
restrictions gives a strictly invariant representative in the same
class. Triality forces the three restrictions to agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open Finset

namespace Triality
def associator (i : ZMod 2) (a b c : Klein) : ℂˣ :=
  ∏ g : Three, Klein.associator (i,i,i) (rotate g a) (rotate g b) (rotate g c)

theorem law (i : ZMod 2) : IsAssociatorCocycle (associator i) := by
  intro a b c d
  unfold associator
  simp only [← prod_mul_distrib,map_mul]
  exact prod_congr rfl (fun g _ => Klein.law (i,i,i) _ _ _ _)

theorem normalized (i : ZMod 2) : IsNormalizedAssociator (associator i) :=
  (law i).normalized_of_middle (by
    intro a b
    simp [associator,(Klein.normalized (i,i,i)).middle])

theorem invariant (i : ZMod 2) (g : Three) (a b c : Klein) :
    associator i (rotate g a) (rotate g b) (rotate g c) = associator i a b c := by
  unfold associator
  simpa only [Equiv.coe_mulRight,map_mul,MulAut.mul_apply] using
    (Equiv.prod_comp (Equiv.mulRight g) fun t =>
      Klein.associator (i,i,i) (rotate t a) (rotate t b) (rotate t c))

theorem restriction (i : ZMod 2) (a : Klein) (ha : a ≠ 1) :
    associator i a a a = root i := by
  have eq (g : Three) : Klein.restriction (i,i,i) (rotate g a) = i :=
    (show ∀ (j : ZMod 2) (x : Klein), x ≠ 1 → Klein.restriction (j,j,j) x = j by
      decide +kernel) i _ (mt (rotate g).map_eq_one_iff.mp ha)
  unfold associator
  simp only [Klein.diag,eq,prod_const,card_univ,card_three]
  rw [← root_nsmul, (show ∀ j : ZMod 2, 3 • j = j by decide +kernel)]

theorem recognized {ω : Klein → Klein → Klein → ℂˣ} (h : IsAssociatorCocycle ω)
    (n : IsNormalizedAssociator ω)
    (fixed : ∀ g, h.cohomologyClass = (h.comap (rotate g).toMonoidHom).cohomologyClass) :
    ∃! i : ZMod 2, (law i).cohomologyClass = h.cohomologyClass := by
  have same (g : Three) (a : Klein) : ω a a a = ω (rotate g a) (rotate g a) (rotate g a) :=
    (Klein.cohomologous_iff h n Klein.roots (h.comap (rotate g).toMonoidHom)
      (n.comap (rotate g).toMonoidHom)).mp
      ((h.cohomologyClass_eq_iff _).mp (fixed g)) a
  obtain ⟨i,p⟩ := exists_root _ (Klein.diagonal_sq h n Klein.x)
  have nx : Klein.x ≠ 1 := by decide +kernel
  refine ⟨i,?_,fun j eq => ?_⟩
  · apply ((law i).cohomologyClass_eq_iff h).mpr
    apply (Klein.cohomologous_iff (law i) (normalized i) Klein.roots h n).mpr
    intro a
    by_cases ha : a = 1
    · rw [ha,(normalized i).left,n.left]
    rw [restriction i a ha,p]
    obtain ⟨g,rfl⟩ := rotate_orbit a ha
    exact same g _
  · have d := (Klein.cohomologous_iff (law j) (normalized j) Klein.roots h n).mp
      (((law j).cohomologyClass_eq_iff h).mp eq) Klein.x
    rw [restriction _ _ nx,← p] at d
    exact root_injective d

end Triality
end CatLib.RankFour.RepA4
