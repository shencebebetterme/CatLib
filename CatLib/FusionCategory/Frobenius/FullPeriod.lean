/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:48:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullTwist
public import CatLib.FusionCategory.Frobenius.CrossingPeriod

/-! # Finite local monodromy for disk twists of every size -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidPadding
open CategoryTheory MonoidalCategory Limits ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] {n : ℕ}

open Alexander FusionCenter
variable (r : RibbonStructure C) (X : C)

theorem full_balance_pow (n k : ℕ) :
    move X (fullTwist n ^ k) ≫ powerMap ((twist r X)^k).asIso.hom n =
      ((twist r (word X n))^k).asIso.hom := by
  induction k with
  | zero =>
    simp only [pow_zero,Aut.one_asIso,Iso.refl_hom,powerMap_id,move,map_one,Category.comp_id]
  | succ k ih =>
    rw [pow_succ',pow_succ',pow_succ',move_mul,Aut.mul_asIso,Iso.trans_hom,
      Aut.mul_asIso,Iso.trans_hom,powerMap_comp,Category.assoc,
      ← Category.assoc (move X (fullTwist n)),move_powerMap,Category.assoc,
      ← Category.assoc,ih]
    exact congrArg (_ ≫ ·) (full_balance X r.toBraidingTwist n)

variable [Fintype (SimpleClass C)]

theorem full_period (n : ℕ) :
    action X (𝟙_ C) n (fullTwist n ^ ribbonTwistLevel r) = 1 := by
  have h := full_balance_pow r X n (ribbonTwistLevel r)
  rw [twist_level,twist_level,Aut.one_asIso,Iso.refl_hom,powerMap_id,Category.comp_id] at h
  exact Aut.ext (Iso.ext h)

theorem DiskTwist.period {b : GroupOn n} (h : DiskTwist b) :
    action X (𝟙_ C) n (b ^ ribbonTwistLevel r) = 1 := by
  induction h with
  | full n => exact full_period r X n
  | @add n b _ ih =>
    rw [← map_pow]
    apply Aut.ext
    apply Iso.ext
    change move X (addStrand n _) = 𝟙 _
    rw [move_addStrand]
    unfold move
    rw [ih,Aut.one_asIso,Iso.refl_hom,id_whiskerRight]
    rfl
  | conjugate _ _ ih =>
    rw [conj_pow,map_mul,map_mul,ih,map_inv,mul_one,mul_inv_cancel]

open ColoredBraid

theorem colored_twist_period (F : I → C) [HasBiproduct F] (w : Fin n → I)
    (S : C) (c : stabilizer w) (h : DiskTwist c.val) :
    multiplicityAction w ℂ F S (c ^ ribbonTwistLevel r) = 1 := by
  apply LinearMap.ext
  intro v
  apply inclusion_injective w ℂ F S
  rw [intertwine]
  change _ ≫ (action (⨁ F) (𝟙_ C) n (c.val ^ ribbonTwistLevel r)).asIso.hom = _
  rw [h.period r (⨁ F)]
  exact Category.comp_id _

end CatLib.Frobenius.BraidPadding
