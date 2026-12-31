/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:14:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PrimaryExclusion

/-! # Block matrices for induction from finite covers
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing External.Companion External.Companion.Weights Filter Topology
open Pencil
variable {I D R S F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [Group G] [TopologicalSpace G] {x : F} {J : Chart x G}
    {L : MRep G D R} {U : Matrix D D R} {α : F →* F} {σ : G →* G} {p ℓ : ℕ}

def permute (a : I → I) (M : I → Matrix D D R) : Matrix (I × D) (I × D) R :=
  Matrix.of fun i j => if j.1 = a i.1 then M i.1 i.2 j.2 else 0

omit [Fintype I] [Fintype D] in
theorem permute_one :
    permute (id : I → I) (fun _ => (1 : Matrix D D R)) = 1 := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  simp only [permute,id_eq,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

omit [DecidableEq D] in
theorem permute_mul (a b : I → I) (M N : I → Matrix D D R) :
    permute a M * permute b N = permute (b ∘ a) (fun i => M i * N (a i)) := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (a i) (fun t ne => by simp [permute,ne])]
  by_cases e : j = b (a i)
  · simp [permute,e,Matrix.mul_apply]
  simp [permute,e]

theorem permute_unit (M : I → Matrix D D R) (a : ∀ i, IsUnit (M i)) :
    IsUnit (permute id M) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨permute id (fun i => (a i).unit.inv),?_⟩
  rw [permute_mul]
  have e : (fun i => M i * (a i).unit.inv) = fun i => 1 :=
    funext fun i => (a i).unit.val_inv
  exact (congrArg (permute id) e).trans permute_one

theorem map_permute (f : R →+* S) (a : I → I) (M : I → Matrix D D R) :
    f.mapMatrix (permute a M) = permute a (fun i => f.mapMatrix (M i)) := by
  ext i j
  simp [permute,apply_ite f]

end CatLib.Frobenius.Deformation
