/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:23:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BranchFrames

/-! # A single list of meridians for the two branches -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

open ArtinBraid Disk.Cuts Sphere Blocks External
variable {n r ℓ p i j : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

theorem face_bounds (u : Face n) :
    n-u.j < n-u.i ∧ n-u.i ≤ n-1 := by
  have a := Finset.mem_Icc.mp (u.valid u.proper.1)
  have b := Finset.mem_Icc.mp (u.valid u.proper.2.1)
  have := u.proper.2.2.1
  omega

theorem branch_le_iff (u : Face n) {L : Subgroup (Ordered r n)} :
    u.branch r ≤ L ↔ ∀ i j, i < j → j ≤ n-1 → Kept (n-u.j) (n-u.i) i j →
      reorder r u.braid (meridian r n i j) ∈ L := by
  have x := Finset.mem_Icc.mp (u.valid u.proper.1)
  have y := Finset.mem_Icc.mp (u.valid u.proper.2.1)
  have := u.proper.2.2.1
  rw [OrderedFace.branch,sup_le_iff,orderedMoving,orderedMoving,
    Subgroup.closure_le,Subgroup.closure_le,full_marks]
  constructor
  · rintro ⟨l,h⟩ i j ij jn k
    rcases k with ⟨a,b⟩|⟨a,b⟩
    · exact l ⟨n-j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,
        n-i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,by omega,rfl⟩
    exact h ⟨n-j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,
      n-i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,by omega,rfl⟩
  intro h
  constructor <;> rintro _ ⟨a,m,b,v,ab,rfl⟩ <;>
    simp only [Disk.Cuts.inner,outer,Finset.mem_filter,Finset.mem_Icc] at m v <;>
    have q := h (n-b) (n-a) (by omega) (by omega) (by unfold Kept; omega) <;>
    rw [meridian,band,Nat.sub_sub_self (by omega : a ≤ n),
      Nat.sub_sub_self (by omega : b ≤ n)] at q <;> exact q

end Association

end CatLib.Frobenius.Growth
