/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 10:53:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrictBands

/-! # Boundary detection from any short diagonal of small rank -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)
open ArcIndex

theorem Rotation.position {a b c d : S} (p : Rotation n r a b c d) (i : S) :
    pos (p.shift i) = pos i := by
  let f := S.orderIsoOfFin rfl
  let g := p.marks.orderIsoOfFin rfl
  have h := Finset.orderEmbOfFin_unique p.size (f := fun j => (p.shift (f j)).val)
    (fun j => (p.shift (f j)).property) (fun _ _ le => p.mono (f.strictMono le))
  apply (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := p.marks)
    (h := rfl) (h' := p.size) (i := g.symm (p.shift i)) (j := f.symm i)).mp
  rw [← h]
  change (g (g.symm (p.shift i))).val = (p.shift (f (f.symm i))).val
  rw [g.apply_symm_apply,f.apply_symm_apply]

/-- A rotation moves a short diagonal one position to the left. It
preserves the ordered boundary problem and the rank of this twist. -/
theorem WindowWitness.short_rank (w : WindowWitness B β x) (size : 6 ≤ S.card)
    {b c d : S} (bc : Gap b c) (cd : Gap c d) :
    S.card ≤ 2 * imageDim (B.ρ (bothEnds n r b d) - 1) + 2 := by
  induction e : pos b using Nat.strong_induction_on generalizing S with
  | h k ih =>
    let f := S.orderIsoOfFin rfl
    by_cases z : pos b = 0
    · let y := f ⟨S.card-1,by omega⟩
      have hy : pos y = S.card-1 := congrArg Fin.val (f.symm_apply_apply _)
      apply w.first_linear size bc cd (z := y)
      intro i
      have := below i
      rw [ArcIndex.le,ArcIndex.le]
      omega
    have := below b
    let a := f ⟨pos b-1,by omega⟩
    have ha : pos a = pos b-1 := congrArg Fin.val (f.symm_apply_apply _)
    have ab : Gap a b := consecutive_pos (by omega)
    obtain ⟨p⟩ := rotate_three r w.ok ab bc cd
    let : FiniteDimensional ℂ (pull B (packetPull p.eq)) := inferInstanceAs (FiniteDimensional ℂ B)
    obtain ⟨_,W⟩ := w.pull_witness p.ok p.size p.eq
    have step {u v : S} (g : Gap u v) : Gap (p.shift u) (p.shift v) :=
      consecutive_pos (by rw [p.position,p.position]; exact g.index)
    have rank := ih (pos (p.shift a)) (by rw [p.position]; omega) W
      (by rw [p.size]; exact size) (step ab) (step bc) rfl
    change p.marks.card ≤ 2 * imageDim (B.ρ
      (packetPull p.eq (bothEnds n r (p.shift a) (p.shift c))) - 1) + 2 at rank
    rwa [p.size,p.moved] at rank

/-- A single short diagonal of low rank suffices in every dimension.
The rank can only decrease on an irreducible subrepresentation. -/
theorem joint_of_short_rank (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (ss : B.ρ.IsSemisimpleRepresentation) {a b c : S} (ab : Gap a b) (bc : Gap b c)
    (small : 2 * imageDim (B.ρ (bothEnds n r a c) - 1) + 2 < S.card) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_simple_subrepresentations _ B ss
  intro C _ irr i inj eq γ hγ
  by_contra bad
  choose y hy using omitted C γ ok (by omega) hγ
  have w : WindowWitness C γ y := ⟨hr,ok,by omega,irr,hγ,bad,hy⟩
  let g := bothEnds n r a c
  let U := LinearMap.range (C.ρ g - 1)
  let f : U →ₗ[ℂ] LinearMap.range (B.ρ g - 1) :=
    (i.comp U.subtype).codRestrict _ (by
      rintro ⟨_,u,rfl⟩
      refine ⟨i u,?_⟩
      change B.ρ g (i u) - i u = i (C.ρ g u - u)
      rw [map_sub,eq])
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have le : imageDim (C.ρ g - 1) ≤ imageDim (B.ρ g - 1) :=
    LinearMap.finrank_le_finrank_of_injective fi
  exact (not_le.mpr small) ((w.short_rank size ab bc).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _))

end CatLib.Frobenius.External.Chord
