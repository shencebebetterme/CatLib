/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:33:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DoubleBand

/-! # At minimum rank, moving pairs of neighboring packets cannot overlap -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)

open ArcIndex

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem band_omit (size : 6 ≤ S.card) {a t z : S} (at' : a < t) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) (O : Finset S) (L : Submodule ℂ (B × ℂ))
    (sub : L ≤ LinearMap.range (F a t))
    (h : ∀ i ∉ O, ∀ y ∈ LinearMap.range (F a t),
        (∀ u v p : S, Gap u v → Gap v p → p ≤ t → i ≠ u → i ≠ v → F u p y = 0) → y ∈ L) :
    S.card ≤ 2 * finrank ℂ L + O.card + 2 := by
  let I := (Finset.univ \ {t,z} : Finset S)
  have count := w.band_count at' L sub (I \ O) (by
    intro i hi
    obtain ⟨hi,out⟩ := Finset.mem_sdiff.mp hi
    simp [I] at hi
    have l : i < t := by
      have := tz.out i
      have := (ends i).2
      grind
    obtain ⟨k,ik,kt⟩ := next_gap l
    obtain ⟨y,mem,nz,f⟩ := w.band_vector size at' tz ends ik kt
    refine ⟨y,h i out y mem ?_,nz,f⟩
    intro u v p uv vp pt iu iv
    let K := stabilizes (homogeneous β) y
    have edge (s q : S) (g : Gap s q) : twist (strand n) s.val (q.val-s.val) ∈ braidLift K := by
      apply (twist_lift _ w.ok g.lt).mpr
      exact sub_eq_zero.mp (show F s q y = 0 by rw [w.edge_zero g,LinearMap.zero_apply])
    have b := f u v v p uv le_rfl vp pt iu iv
    rw [band_eq (show u.val ≤ v.val from uv.lt.le) le_rfl (show v.val ≤ p.val from vp.lt.le),
      Nat.sub_self,twist,mul_one,(braidLift K).mul_mem_cancel_right ((braidLift K).inv_mem (edge v p vp)),
      (braidLift K).mul_mem_cancel_left ((braidLift K).inv_mem (edge u v uv))] at b
    exact sub_eq_zero.mpr ((twist_lift K w.ok (uv.lt.trans vp.lt)).mp b))
  have bound : (Finset.univ : Finset S).card ≤ I.card + ({t,z} : Finset S).card :=
    Finset.card_le_card_sdiff_add_card
  rw [Finset.card_univ,Fintype.card_coe] at bound
  have pair : ({t,z} : Finset S).card ≤ 2 := Finset.card_le_two
  have : I.card ≤ (I \ O).card + O.card := Finset.card_le_card_sdiff_add_card
  omega

theorem matching (size : 6 ≤ S.card) {a b c d t z : S}
    (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (dt : d ≤ t) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z)
    (small : 2 * imageDim (F a t) + 2 ≤ S.card) :
    LinearMap.range (F a t) ≤ LinearMap.ker (F a c) ∨
      LinearMap.range (F a t) ≤ LinearMap.ker (F b d) := by
  by_contra! h
  let L := LinearMap.range (F a t)
  let U := L ⊓ LinearMap.ker (F a c)
  let V := L ⊓ LinearMap.ker (F b d)
  have ct := cd.lt.le.trans dt
  have at' := (ab.lt.trans bc.lt).trans_le ct
  have u := Submodule.finrank_lt_finrank_of_lt (show U < L from
    lt_iff_le_not_ge.mpr ⟨inf_le_left,fun le => h.1 (le.trans inf_le_right)⟩)
  have v := Submodule.finrank_lt_finrank_of_lt (show V < L from
    lt_iff_le_not_ge.mpr ⟨inf_le_left,fun le => h.2 (le.trans inf_le_right)⟩)
  have count := w.band_omit size at' tz ends {a,b,c} (U ⊓ V)
    (inf_le_left.trans inf_le_left) (by
      intro i hi y hy fix
      simp at hi
      exact ⟨⟨hy,fix _ _ _ ab bc ct hi.1 hi.2.1⟩,⟨hy,fix _ _ _ bc cd dt hi.2.1 hi.2.2⟩⟩)
  have : ({a,b,c} : Finset S).card ≤ 3 := Finset.card_le_three
  change 2 * finrank ℂ L + 2 ≤ S.card at small
  have eu : U ⊓ V = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have ev : U ⊓ V = V := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  have f := w.band_omit size at' tz ends {b} U inf_le_left (by
    intro i hi y hy fix
    have ib := Finset.notMem_singleton.mp hi
    by_cases ia : i = a
    · rw [← eu,ev]
      exact ⟨hy,fix _ _ _ bc cd dt ib (ia ▸ (ab.lt.trans bc.lt).ne)⟩
    exact ⟨hy,fix _ _ _ ab bc ct ia ib⟩)
  rw [Finset.card_singleton] at f
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord
