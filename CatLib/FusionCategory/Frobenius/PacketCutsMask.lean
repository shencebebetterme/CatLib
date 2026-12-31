/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:07:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeleteAcrossBlocks

/-! # Ordered boundary marks with one retained strand in each block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

/-- The cuts include both ends. Only the positive ones label marks.
The mask may retain any one of the strands in each block. -/
structure Division (n m : ℕ) where
  mask : Mask n m
  cut : ℕ → ℕ
  zero : cut 0 = 0
  last : cut m = n
  count : ∀ i, i ≤ m → mask.count (cut i) = i

theorem lt_of_count (p : Mask n m) {a b : ℕ} (h : p.count a < p.count b) : a < b :=
  lt_of_not_ge (fun t => h.not_ge (p.mono t))

theorem moving_mono {S T : Finset ℕ} (le : S ⊆ T) {b : GroupOn n} :
    orderedMoving r b S ≤ orderedMoving r b T := by
  apply Subgroup.closure_mono
  rintro _ ⟨i,hi,j,hj,ij,rfl⟩
  exact ⟨i,le hi,j,le hj,ij,rfl⟩

theorem interval_val (ij : i ≤ j) (jn : j ≤ n) :
    (between n i j).val = twist (strand n) i (j-i) := by
  rcases ij.eq_or_lt with rfl|lt
  · simp [between,twist]
  exact between_val lt jn

theorem ends (r : ℕ) (hi : i ≤ n) :
    projection r _ (between n 0 i) = projection r _ (between n i n) := by
  apply Double.include_injective
  change Double.project r n (between n 0 i).val = Double.project r n (between n i n).val
  rw [interval_val (Nat.zero_le _) hi,Nat.sub_zero,interval_val hi le_rfl]
  exact Double.full_complement r (Nat.add_sub_of_le hi)

namespace Division
variable (p : Division n m)

def marks := (Finset.Icc 1 m).image p.cut
def allCuts := (Finset.Icc 0 m).image p.cut

theorem lt (ij : i < j) (jm : j ≤ m) : p.cut i < p.cut j := by
  apply lt_of_count p.mask
  rw [p.count _ (by omega),p.count _ jm]
  exact ij

theorem le (ij : i ≤ j) (jm : j ≤ m) : p.cut i ≤ p.cut j := by
  rcases ij.eq_or_lt with rfl|ij
  · exact le_rfl
  exact (p.lt ij jm).le

theorem bound (im : i ≤ m) : p.cut i ≤ n := (p.le im le_rfl).trans p.last.le

theorem valid : p.marks ⊆ Finset.Icc 1 n := by
  intro a ha
  obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
  have v := p.lt (show 0 < i by omega) hi
  rw [p.zero] at v
  exact Finset.mem_Icc.mpr ⟨v,p.bound hi⟩

theorem inj : Set.InjOn p.cut ↑(Finset.Icc 1 m) := by
  intro i hi j hj h
  rw [← p.count i (Finset.mem_Icc.mp hi).2,← p.count j (Finset.mem_Icc.mp hj).2,h]

theorem size : p.marks.card = m := by
  rw [marks,Finset.card_image_of_injOn p.inj,Nat.card_Icc]
  omega

theorem all_eq : p.allCuts = insert 0 p.marks := by
  have e : Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [allCuts,e,Finset.image_insert,p.zero,marks]

theorem all_bound {a : ℕ} (h : a ∈ p.allCuts) : a ≤ n := by
  obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp h
  exact p.bound (Finset.mem_Icc.mp u).2

theorem cut_mem (im : i ≤ m) : p.cut i ∈ p.allCuts :=
  Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _,im⟩)

theorem moving (r : ℕ) (a : GroupOn n) :
    orderedMoving r a p.allCuts = orderedMoving r a p.marks := by
  rw [p.all_eq]
  apply le_antisymm _ (moving_mono (Finset.subset_insert _ _))
  rw [orderedMoving,Subgroup.closure_le]
  rintro _ ⟨u,hu,v,hv,uv,rfl⟩
  have t : v ∈ p.marks := (Finset.mem_insert.mp hv).resolve_left (by omega)
  rcases Finset.mem_insert.mp hu with rfl|s
  · have b := (Finset.mem_Icc.mp (p.valid t)).2
    rw [ends r b]
    rcases b.eq_or_lt with rfl|b
    · simp [between]
    have mn : 1 ≤ m := by
      obtain ⟨j,z,_⟩ := Finset.mem_image.mp t
      exact (Finset.mem_Icc.mp z).1.trans (Finset.mem_Icc.mp z).2
    have nm : n ∈ p.marks :=
      Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨mn,le_rfl⟩,p.last⟩
    exact Subgroup.subset_closure ⟨_,t,_,nm,b,rfl⟩
  exact Subgroup.subset_closure ⟨_,s,_,t,uv,rfl⟩

end Division

end CatLib.Frobenius.Growth.Association.Blocks
