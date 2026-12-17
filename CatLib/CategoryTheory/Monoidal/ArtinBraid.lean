/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:39:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Symmetrizer
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.PresentedGroup
public import CatLib.GroupTheory.AdjacentPermutation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Artin braid actions on tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
/-- The positive Artin relators written in the free group on adjacent crossings. -/
inductive Relation (n : ℕ) : FreeGroup (Fin (n-1)) → Prop where
  | distant (i j : Fin (n-1)) (h : i.val+1 < j.val) :
      Relation n ((FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹)
  | adjacent (i j : Fin (n-1)) (h : j.val = i.val+1) :
      Relation n ((FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)
/-- The algebraically presented n-strand braid group. -/
abbrev GroupOn (n : ℕ) := PresentedGroup {r | Relation n r}
def generator (n : ℕ) : Fin (n-1) → GroupOn n := PresentedGroup.of
def lift {n : ℕ} {G : Type*} [Group G] (g : Fin (n-1) → G)
    (far : ∀ i j : Fin (n-1), i.val+1 < j.val → g i * g j = g j * g i)
    (near : ∀ i j : Fin (n-1), j.val = i.val+1 → g i * g j * g i = g j * g i * g j) : GroupOn n →* G :=
  PresentedGroup.toGroup (f := g) (by
    intro r hr
    cases hr with
    | distant i j h => simp [far i j h]
    | adjacent i j h => simp [near i j h])
@[simp] theorem lift_generator {n : ℕ} {G : Type*} [Group G] (g : Fin (n-1) → G) (far near) (i) :
    lift g far near (generator n i) = g i := PresentedGroup.toGroup.of _
/-- Forget the crossings and retain just the permutation of the endpoints. -/
def endpointPerm (n : ℕ) : GroupOn n →* Equiv.Perm (Fin n) :=
  lift (fun i ↦ AdjacentRelations.transposition n i.val)
    (fun i j hij ↦ (AdjacentRelations.transposition_relations n).distant i j hij (by omega))
    (fun i j hj ↦ by rw [hj]; exact (AdjacentRelations.transposition_relations n).braid i (by omega))
theorem endpointPerm_surjective (n : ℕ) : Function.Surjective (endpointPerm n) := by
  intro x
  have hm : x ∈ AdjacentRelations.generated n (AdjacentRelations.transposition n) := by
    rw [AdjacentRelations.generated_transposition]; trivial
  induction hm using Submonoid.closure_induction_left with
  | one => exact ⟨1, map_one _⟩
  | mul_left p hp _ _ ih =>
    obtain ⟨i,hi,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := ih
    refine ⟨generator n ⟨i,by omega⟩ * b, ?_⟩
    rw [map_mul]
    exact congrArg (fun t ↦ t * endpointPerm n b) (lift_generator _ _ _ _)
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X V : C)
local notation "T" => tensorRight X
local notation "P" => InvolutiveCrossing.power (tensorRight X) V
/-- Interchange the last two tensor factors with all associators explicit. -/
def lastCrossing (Y : C) : ((Y ⊗ X) ⊗ X) ≅ ((Y ⊗ X) ⊗ X) :=
  α_ Y X X ≪≫ whiskerLeftIso Y (β_ X X) ≪≫ (α_ Y X X).symm
theorem lastCrossing_natural {Y Z : C} (f : Y ⟶ Z) :
    (T).map ((T).map f) ≫ (lastCrossing X Z).hom = (lastCrossing X Y).hom ≫ (T).map ((T).map f) := by
  change (f ▷ X) ▷ X ≫ _ = _ ≫ (f ▷ X) ▷ X
  simp only [lastCrossing,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  simp only [Category.assoc]
theorem lastCrossing_braid (Y : C) :
    (lastCrossing X (Y ⊗ X)).hom ≫ (T).map (lastCrossing X Y).hom ≫ (lastCrossing X (Y ⊗ X)).hom =
    (T).map (lastCrossing X Y).hom ≫ (lastCrossing X (Y ⊗ X)).hom ≫ (T).map (lastCrossing X Y).hom := by
  let a := (α_ (Y ⊗ X) X X).hom ≫ (α_ Y X (X ⊗ X)).hom
  let b := (α_ Y X (X ⊗ X)).inv ≫ (α_ (Y ⊗ X) X X).inv
  have h := congrArg (fun f => a ≫ Y ◁ f ≫ b) (yang_baxter X X X).symm
  dsimp only [a,b] at h
  change (lastCrossing X (Y ⊗ X)).hom ≫ (lastCrossing X Y).hom ▷ X ≫ (lastCrossing X (Y ⊗ X)).hom =
    (lastCrossing X Y).hom ▷ X ≫ (lastCrossing X (Y ⊗ X)).hom ≫ (lastCrossing X Y).hom ▷ X
  simp only [lastCrossing,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom]
  convert h using 1 <;> monoidal
/-- Place a crossing at depth i, counted from the right. -/
def crossing : (n : ℕ) → ℕ → (P n ≅ P n)
  | 0, _ => Iso.refl _
  | n+1, i+1 => (T).mapIso (crossing n i)
  | 1, 0 => Iso.refl _
  | n+2, 0 => lastCrossing X (P n)
theorem crossing_braid (n i : ℕ) (hi : i+2 < n) :
    (crossing X V n i).hom ≫ (crossing X V n (i+1)).hom ≫ (crossing X V n i).hom =
      (crossing X V n (i+1)).hom ≫ (crossing X V n i).hom ≫ (crossing X V n (i+1)).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [add_comm 2 m]
      exact lastCrossing_braid X (P m)
    | succ i =>
      change (T).map _ ≫ (T).map _ ≫ (T).map _ = (T).map _ ≫ (T).map _ ≫ (T).map _
      simp only [← (T).map_comp, ih i (by omega)]
theorem crossing_distant (n i j : ℕ) (hij : i+1 < j) (hj : j+1 < n) :
    (crossing X V n i).hom ≫ (crossing X V n j).hom =
      (crossing X V n j).hom ≫ (crossing X V n i).hom := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
      rw [add_comm 2 l]
      exact (lastCrossing_natural X (crossing X V m l).hom).symm
    | succ i =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      change (T).map _ ≫ (T).map _ = (T).map _ ≫ (T).map _
      rw [← (T).map_comp, ← (T).map_comp, ih i l (by omega) (by omega)]
/-- The Artin group acts on the tensor power of any object in a braided monoidal category. -/
def action (n : ℕ) : GroupOn n →* Aut (P n) :=
  lift (fun i ↦ Aut.of (crossing X V n i.val))
    (fun i j hij ↦ Aut.ext (Iso.ext ((crossing_distant X V n i j hij (by omega)).symm)))
    (fun i j hj ↦ Aut.ext (Iso.ext (by
      change _ ≫ _ ≫ _ = _ ≫ _ ≫ _
      simpa [hj] using crossing_braid X V n i (by omega))))
@[simp] theorem action_generator (n : ℕ) (i : Fin (n-1)) :
    action X V n (generator n i) = Aut.of (crossing X V n i.val) := lift_generator ..
end CatLib.ArtinBraid
