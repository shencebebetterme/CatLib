/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:47:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureBraid
public import CatLib.FusionCategory.Frobenius.BraidPadding

/-! # Full twists and their action by balancing

An extra strand travels around its entire prefix, first crossing the
nearest strand, continuing around the shorter prefix, and returning.
Combining this loop with the full twist of the prefix gives the full
twist on all strands. All loops have trivial endpoint permutation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidPadding
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {n : ℕ}

theorem pure_add {b : GroupOn n} (hb : endpointPerm n b = 1) :
    endpointPerm (n+1) (addStrand n b) = 1 := by
  have h : (endpointPerm n).ker ≤ ((endpointPerm (n+1)).comp (addStrand n)).ker := by
    rw [pure_eq]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change endpointPerm (n+1) (addStrand n (generator n i ^ 2)) = 1
    rw [map_pow,addStrand_generator,map_pow,endpointPerm,lift_generator,pow_two]
    exact (AdjacentRelations.transposition_relations _).square _ (by omega)
  exact h (MonoidHom.mem_ker.mpr hb)

/-- Loop the last strand around all strands of its prefix. -/
def around : (n : ℕ) → GroupOn (n+1)
  | 0 => 1
  | n+1 => generator (n+2) ⟨0,by omega⟩ * addStrand (n+1) (around n) *
      generator (n+2) ⟨0,by omega⟩

def fullTwist : (n : ℕ) → GroupOn n
  | 0 => 1
  | n+1 => addStrand n (fullTwist n) * around n

theorem around_pure (n : ℕ) : endpointPerm (n+1) (around n) = 1 := by
  induction n with
  | zero => rw [around,map_one]
  | succ n ih =>
    rw [around,map_mul,map_mul,pure_add ih,mul_one,endpointPerm,lift_generator]
    exact (AdjacentRelations.transposition_relations _).square _ (by simp)

theorem full_pure (n : ℕ) : endpointPerm n (fullTwist n) = 1 := by
  induction n with
  | zero => rw [fullTwist,map_one]
  | succ n ih => rw [fullTwist,map_mul,pure_add ih,around_pure,mul_one]

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X : C)

theorem move_mul (a b : GroupOn n) : move X (a*b) = move X b ≫ move X a := by
  unfold move
  rw [map_mul,Aut.mul_asIso,Iso.trans_hom]

theorem move_first (n : ℕ) : move X (generator (n+2) ⟨0,by omega⟩) =
    (lastCrossing X (word X n)).hom := by
  unfold move
  rw [action_generator]
  rfl

theorem around_action (n : ℕ) :
    move X (around n) = (doubleBraiding (word X n) X).hom := by
  induction n with
  | zero =>
    change move X (1 : GroupOn 1) = (β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom
    unfold move
    rw [map_one]
    simp [braiding_tensorUnit_left,braiding_tensorUnit_right]
  | succ n ih =>
    rw [around,move_mul,move_mul,move_first,move_addStrand,ih]
    change _ = (β_ (word X n ⊗ X) X).hom ≫ (β_ X (word X n ⊗ X)).hom
    rw [braiding_tensor_left_hom,braiding_tensor_right_hom]
    simp only [lastCrossing,whiskerLeftIso_hom,Iso.trans_hom,Iso.symm_hom,
      doubleBraiding,comp_whiskerRight,Category.assoc,Iso.hom_inv_id_assoc]

/-- The disk twist followed by all individual frame rotations is the
categorical twist on the entire tensor product. -/
theorem full_balance (t : BraidingTwist C) (n : ℕ) :
    move X (fullTwist n) ≫ powerMap (t.θ.hom.app X) n = t.θ.hom.app (word X n) := by
  induction n with
  | zero =>
    change move X (1 : GroupOn 0) ≫ 𝟙 _ = t.θ.hom.app (𝟙_ C)
    simp [move,twist_tensorUnit t]
  | succ n ih =>
    rw [fullTwist,move_mul,move_addStrand,around_action,powerMap,Category.assoc,
      whiskerRight_comp_tensorHom,ih]
    exact (t.tensor (word X n) X).symm

/-- Twists around subdisks, allowing any braid to move the subdisk. -/
inductive DiskTwist : {n : ℕ} → GroupOn n → Prop
  | full (n : ℕ) : DiskTwist (fullTwist n)
  | add {n : ℕ} {b : GroupOn n} (h : DiskTwist b) : DiskTwist (addStrand n b)
  | conjugate {n : ℕ} {b : GroupOn n} (h : DiskTwist b) (a : GroupOn n) :
      DiskTwist (a * b * a⁻¹)

theorem DiskTwist.pure {b : GroupOn n} (h : DiskTwist b) : endpointPerm n b = 1 := by
  induction h with
  | full n => exact full_pure n
  | add _ ih => exact pure_add ih
  | conjugate _ _ ih => rw [map_mul,map_mul,ih,map_inv,mul_one,mul_inv_cancel]

omit [BraidedCategory C] in
theorem powerMap_id (n : ℕ) : powerMap (𝟙 X) n = 𝟙 _ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powerMap,ih,id_tensorHom_id]; rfl

omit [BraidedCategory C] in
theorem powerMap_comp (f g : X ⟶ X) (n : ℕ) :
    powerMap (f ≫ g) n = powerMap f n ≫ powerMap g n := by
  induction n with
  | zero => simp [powerMap]
  | succ n ih => rw [powerMap,powerMap,powerMap,tensorHom_comp_tensorHom,ih]

end CatLib.Frobenius.BraidPadding
