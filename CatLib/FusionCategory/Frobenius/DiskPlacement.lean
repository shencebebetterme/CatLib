/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:02:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidPadding
public import CatLib.FusionCategory.Frobenius.BlockInduction
public import CatLib.FusionCategory.Frobenius.MultidegreeProduct

/-! # Placing a braid on a consecutive list of strands

Indices of generators count from the right. In a concatenation the
right list keeps its indices and the left list shifts by its length.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

def front (n : ℕ) : (m : ℕ) → GroupOn n →* GroupOn (n+m)
  | 0 => MonoidHom.id _
  | m+1 => (addStrand _).comp (front n m)

@[simp] theorem front_generator (n m : ℕ) (i : Fin (n-1)) :
    front n m (generator n i) = generator (n+m) ⟨i.val + m,by omega⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    erw [front,MonoidHom.comp_apply,ih,addStrand_generator]
    rfl

def depth (m n : ℕ) (i : Fin (n - 1)) : Fin (m + n - 1) := ⟨i.val, by omega⟩

def back (m n : ℕ) : GroupOn n →* GroupOn (m + n) :=
  ArtinBraid.lift (fun i ↦ generator (m + n) (depth m n i))
    (fun i j hij ↦ by
      have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation (m + n) r})
        (x := FreeGroup.of (depth m n i) * FreeGroup.of (depth m n j))
        (y := FreeGroup.of (depth m n j) * FreeGroup.of (depth m n i))
        (Relation.distant _ _ (by simp only [depth]; omega))
      simpa only [generator, PresentedGroup.of, map_mul] using e)
    (fun i j hij ↦ by
      have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation (m + n) r})
        (x := FreeGroup.of (depth m n i) * FreeGroup.of (depth m n j) * FreeGroup.of (depth m n i))
        (y := FreeGroup.of (depth m n j) * FreeGroup.of (depth m n i) * FreeGroup.of (depth m n j))
        (Relation.adjacent _ _ (by simp only [depth]; omega))
      simpa only [generator, PresentedGroup.of, map_mul] using e)

@[simp] theorem back_generator (m n : ℕ) (i : Fin (n - 1)) :
    back m n (generator n i) = generator (m + n) (depth m n i) :=
  lift_generator ..


variable {I : Type*} {n m : ℕ}

theorem match_add (a : I) (w : Fin n → I) (g : GroupOn n) :
    append w a ∘ endpointPerm (n+1) (addStrand n g) =
      append (w ∘ endpointPerm n g) a := by
  have hg : g ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator, PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction generalizing w with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    rw [addStrand_generator]
    exact swap_succ w a i
  | one => simp
  | mul a' b _ _ ha hb =>
    rw [map_mul,map_mul,map_mul]
    exact (congrArg (· ∘ endpointPerm _ (addStrand _ b)) (ha w)).trans (hb _)
  | inv a' _ ha =>
    rw [map_inv]
    apply matching_inverse
    rw [ha]
    simp [Function.comp_def]

theorem match_front (a : Fin n → I) (b : Fin m → I) (g : GroupOn n) :
    concat a b ∘ endpointPerm (n+m) (front n m g) =
      concat (a ∘ endpointPerm n g) b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change append (concat a (b ∘ Fin.succ)) (b 0) ∘
      endpointPerm _ (addStrand _ (front n m g)) =
      append (concat (a ∘ endpointPerm n g) (b ∘ Fin.succ)) (b 0)
    rw [match_add,ih]

theorem match_back (a : Fin n → I) (b : Fin m → I) (g : GroupOn m) :
    concat a b ∘ endpointPerm (n+m) (back n m g) =
      concat a (b ∘ endpointPerm m g) := by
  have main (b d : Fin m → I) (g : GroupOn m) (h : d ∘ endpointPerm m g = b) :
      concat a d ∘ endpointPerm (n+m) (back n m g) = concat a b := by
    refine block_induction (fun {m} b d g =>
      concat a d ∘ endpointPerm (n+m) (back n m g) = concat a b) ?_ ?_ ?_ ?_ ?_ g h
    · intros; simp
    · intro r w i j
      rw [back_generator]
      exact swap_zero (concat a w) i j
    · intro r w z i k ih
      rw [back_generator] at ih ⊢
      change append (concat a z) i ∘ endpointPerm _ (addStrand _ (generator (n+r) (depth n r k))) =
        append (concat a w) i
      rw [match_add,ih]
    · intro r w y z c d' _ _ ih jh
      rw [map_mul,map_mul]
      exact (congrArg (· ∘ endpointPerm _ (back _ _ d')) jh).trans ih
    · intro r w z c _ ih
      rw [map_inv]
      exact matching_inverse ih
  exact main _ _ _ rfl

end CatLib.Frobenius.Disk
