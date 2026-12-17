/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:57:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPull

/-! # Rotate three consecutive packets and track the two outer cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}
namespace Chord

structure Rotation (n r : ℕ) {S : Finset ℕ} (a b c d : S) where
  marks : Finset ℕ
  ok : marks ⊆ Finset.Icc 1 n
  size : marks.card = S.card
  shift : S → marks
  mono : StrictMono shift
  braid : GroupOn n
  eq : orderedMoving r braid S = orderedMoving r 1 marks
  moved : packetPull eq (bothEnds n r (shift a) (shift c)) = bothEnds n r b d
  fixed : ∀ u v : S, u < v → (u ≤ a ∨ d ≤ u) → (v ≤ a ∨ d ≤ v) →
    packetPull eq (bothEnds n r (shift u) (shift v)) = bothEnds n r u v

theorem rotate_three (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) {a b c d : S}
    (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) : Nonempty (Rotation n r a b c d) := by
  let i := a.val
  let l := b.val-a.val
  let m := c.val-b.val
  let p := d.val-c.val
  have h₁ : a.val < b.val := ab.lt
  have h₂ : b.val < c.val := bc.lt
  have h₃ : c.val < d.val := cd.lt
  have ha := Finset.mem_Icc.mp (ok a.property)
  have hd := Finset.mem_Icc.mp (ok d.property)
  have eb : i+l = b.val := by omega
  have ec : i+l+m = c.val := by omega
  have ed : i+l+m+p = d.val := by omega
  let U := (S.erase b.val).erase c.val
  have mem (u : ℕ) : u ∈ U ↔ u ≠ c.val ∧ u ≠ b.val ∧ u ∈ S := by simp [U]
  have out (u : S) : u.val ≤ i ∨ d.val ≤ u.val ∨ u.val = b.val ∨ u.val = c.val := by
    have e : u.val ≤ a.val ∨ b.val ≤ u.val := ab.out u
    have f : u.val ≤ b.val ∨ c.val ≤ u.val := bc.out u
    have g : u.val ≤ c.val ∨ d.val ≤ u.val := cd.out u
    omega
  have outside (u : ℕ) (hu : u ∈ U) : u ≤ i ∨ i+l+m+p ≤ u := by
    rw [mem] at hu
    have e := out ⟨u,hu.2.2⟩
    simp only at e
    omega
  have left : i ∈ U := (mem i).mpr ⟨by omega,by omega,a.property⟩
  have right : i+l+m+p ∈ U := by rw [ed]; exact (mem _).mpr ⟨by omega,by omega,d.property⟩
  have bound : ∀ u ∈ U, u ≤ n := fun u h => (Finset.mem_Icc.mp (ok ((mem u).mp h).2.2)).2
  have s : insert (i+l) (insert (i+l+m) U) = S := by
    rw [ec,eb]
    ext v
    simp only [Finset.mem_insert,mem]
    have := b.property
    have := c.property
    grind
  let V := insert (i+m) (insert (i+m+p) U)
  have valid : V ⊆ Finset.Icc 1 n := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact ok ((mem v).mp hv).2.2
  have card : V.card = S.card := by
    have sz := congrArg Finset.card s
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,mem]; omega),
      Finset.card_insert_of_notMem (by rw [mem]; omega)] at sz
    unfold V
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,not_or]; exact ⟨by omega,fun h => by have := outside _ h; omega⟩),
      Finset.card_insert_of_notMem (fun h => by have := outside _ h; omega),sz]
  let f (u : S) := if u.val = b.val then i+m else if u.val = c.val then i+m+p else u.val
  have hf (u : S) : f u ∈ V := by
    simp only [V,Finset.mem_insert,f,mem]
    have := u.property
    split_ifs <;> grind
  let g (u : S) : V := ⟨f u,hf u⟩
  have mono : StrictMono g := by
    intro u v huv
    have h : u.val < v.val := huv
    have := out u
    have := out v
    change f u < f v
    unfold f
    split_ifs <;> omega
  have same (u : S) (hu : u ≤ a ∨ d ≤ u) : (g u).val = u.val := by
    have e : u.val ≤ a.val ∨ d.val ≤ u.val := hu
    change f u = _
    unfold f
    split_ifs <;> omega
  have e := rotate_moving r left right outside bound
  rw [s] at e
  refine ⟨⟨V,valid,card,g,mono,_,e,?_,?_⟩⟩
  · have y : (g c).val = i+m+p := by simp [g,f,bc.lt.ne.symm]
    refine packetPull_twist e (bc.lt.trans cd.lt) (mono (ab.lt.trans bc.lt)) hd.2
      (by rw [y]; omega) ?_
    rw [same a (.inl le_rfl),y,show d.val-b.val = m+p by omega,← eb,
      show i+m+p-a.val = m+p by omega]
    exact roll_second (strand_artin n) i l (m+p) (by omega)
  intro u v h hu hv
  have y := (Finset.mem_Icc.mp (ok v.property)).2
  refine packetPull_twist e h (mono h) y (by rw [same v hv]; exact y) ?_
  rw [same u hu,same v hv]
  exact roll_fixed (strand_artin n) i l (m+p) _ _ (by omega) y
    (by rw [← Nat.add_assoc,ed]; exact hu) (by rw [← Nat.add_assoc,ed]; exact hv)

end Chord
end CatLib.Frobenius.External
