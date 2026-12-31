/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:47:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.UnipotentFixed

/-! # Local eigenvalues on invariants of finite covers

Suppose an open part of inertia acts unipotently and commutes with inertia. Every inertia eigenvalue then occurs on vectors fixed by the open part. A minimal invariant subspace inside the eigenspace gives such a vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Module LinearMap
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace Inertia

variable {I N : Subgroup G} {ρ τ : Representation ℂ G V}

structure UnipotentOn (ρ : Representation ℂ G V) (I N : Subgroup G) : Prop where
  unipotent : ∀ g ∈ I, g ∈ N → IsNilpotent (ρ g - 1)
  commute : ∀ g ∈ I, g ∈ N → ∀ y ∈ I, Commute (ρ g) (ρ y)

theorem UnipotentOn.mono {H : Subgroup G} (u : UnipotentOn ρ I N) (h : H ≤ N) :
    UnipotentOn ρ I H :=
  ⟨fun _ a b => u.unipotent _ a (h b),fun _ a b => u.commute _ a (h b)⟩

theorem fixed_exists {W : Submodule ℂ V} (p : W ≠ ⊥) {M : End ℂ V}
    (u : IsNilpotent (M - 1)) (s : ∀ v ∈ W, M v ∈ W) :
    (W ⊓ (M - 1).ker) ≠ ⊥ := by
  obtain ⟨x,hx,ne⟩ := W.ne_bot_iff.mp p
  obtain ⟨a,h⟩ := u
  have z : ((M - 1)^a) x = 0 := by rw [h,LinearMap.zero_apply]
  clear h
  induction a generalizing x with
  | zero => rw [pow_zero,End.one_apply] at z; exact (ne z).elim
  | succ a ih =>
    by_cases b : (M - 1) x = 0
    · exact (Submodule.ne_bot_iff _).mpr ⟨x,⟨hx,b⟩,ne⟩
    rw [pow_succ,End.mul_apply] at z
    exact ih _ (W.sub_mem (s x hx) hx) b z

variable [FiniteDimensional ℂ V]

theorem UnipotentOn.eigenvector (u : UnipotentOn ρ I N) {g : G} (hg : g ∈ I)
    {z : ℂ} (e : End.HasEigenvalue (ρ g) z) : ∃ v : V, End.HasEigenvector (ρ g) z v ∧
      ∀ t ∈ I, t ∈ N → ρ t v = v := by
  let T : Set (Submodule ℂ V) := {W | W ≠ ⊥ ∧ W ≤ End.eigenspace (ρ g) z ∧
    ∀ t ∈ I, t ∈ N → ∀ v ∈ W, ρ t v ∈ W}
  have a : T.Nonempty := by
    refine ⟨_,e,le_rfl,?_⟩
    intro t ht h v hv
    rw [End.mem_eigenspace_iff] at hv ⊢
    rw [← End.mul_apply,(u.commute _ ht h g hg).symm.eq,End.mul_apply,hv,map_smul]
  obtain ⟨W,⟨p,h,s⟩,minimal⟩ := wellFounded_lt.has_min T a
  obtain ⟨v,hv,ne⟩ := W.ne_bot_iff.mp p
  refine ⟨v,⟨h hv,ne⟩,?_⟩
  intro t ht b
  let Y := W ⊓ (ρ t - 1).ker
  have y : Y ∈ T := by
    refine ⟨fixed_exists p (u.unipotent _ ht b) (s _ ht b),inf_le_left.trans h,?_⟩
    rintro a ha d x ⟨w,k⟩
    refine ⟨s _ ha d x w,?_⟩
    have c := (u.commute _ ht b _ ha).sub_left (Commute.one_left _)
    change (ρ t - 1) x = 0 at k
    change (ρ t - 1) (ρ a x) = 0
    rw [← End.mul_apply,c.eq,End.mul_apply,k,map_zero]
  have inc : Y ≤ W := inf_le_left
  have eq : W ≤ Y := le_of_eq (eq_of_le_of_not_lt inc (minimal _ y)).symm
  have r : (ρ t - 1) v = 0 := (eq hv).2
  rwa [LinearMap.sub_apply,End.one_apply,sub_eq_zero] at r

end Inertia

end CatLib.Frobenius.External.Companion
