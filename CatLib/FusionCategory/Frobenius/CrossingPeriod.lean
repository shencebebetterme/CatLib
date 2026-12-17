/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:23:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureBraid
public import CatLib.FusionCategory.Frobenius.FramedSlots
public import CatLib.FusionCategory.Frobenius.BraidPadding
public import CatLib.FusionCategory.Frobenius.ColoredBraid

/-! # The twist level annihilates all conjugate squares

The balancing identity controls the double crossing on an arbitrary
object, including the biproduct of the colors. Naturality and restriction
then give the period on colored multiplicity spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] {n : ℕ}

open Alexander BraidedCategory FusionCenter
variable [Fintype (SimpleClass C)] (r : RibbonStructure C)

def tensorSquare (X : C) : Aut X →* Aut (X ⊗ X) where
  toFun a := .of (a.asIso ⊗ᵢ a.asIso)
  map_one' := Aut.ext (Iso.ext (id_tensorHom_id X X))
  map_mul' _ _ := Aut.ext (Iso.ext (tensorHom_comp_tensorHom _ _ _ _).symm)

theorem double_period (X : C) :
    (Aut.of (β_ X X) ^ 2) ^ ribbonTwistLevel r = 1 := by
  have e : twist r (X ⊗ X) = tensorSquare X (twist r X) * Aut.of (β_ X X) ^ 2 := by
    rw [pow_two]
    exact Aut.ext (Iso.ext (r.tensor X X))
  have h : Commute (tensorSquare X (twist r X)) (Aut.of (β_ X X)) :=
    Aut.ext (Iso.ext (braiding_naturality (r.θ.hom.app X) (r.θ.hom.app X)).symm)
  have he := twist_level r (X ⊗ X)
  rw [e,(h.pow_right 2).mul_pow,← map_pow,twist_level,map_one,one_mul] at he
  exact he

theorem last_period (X Y : C) :
    (Aut.of (lastCrossing X Y) ^ 2) ^ ribbonTwistLevel r = 1 := by
  let f := (Aut.autMulEquivOfIso (α_ Y X X).symm).toMonoidHom.comp
    ((tensorLeft Y).mapAut (X ⊗ X))
  change (f (Aut.of (β_ X X)) ^ 2) ^ ribbonTwistLevel r = 1
  rw [← map_pow,← map_pow,double_period,map_one]

theorem crossing_period (X V : C) (n i : ℕ) (hi : i+1 < n) :
    (Aut.of (crossing X V n i) ^ 2) ^ ribbonTwistLevel r = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n => exact last_period r X _
    | succ i =>
      change ((tensorRight X).mapAut _ (Aut.of (crossing X V n i)) ^ 2) ^
        ribbonTwistLevel r = 1
      rw [← map_pow,← map_pow,ih i (by omega),map_one]

theorem pair_twist_period (X V : C) {b : GroupOn n} (hb : b ∈ twoStrandTwists n) :
    action X V n (b ^ ribbonTwistLevel r) = 1 := by
  obtain ⟨_,⟨i,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hb
  obtain ⟨a,rfl⟩ := isConj_iff.mp hc
  rw [conj_pow,map_mul,map_mul,map_pow,map_pow,action_generator,crossing_period r X V n i
    (by omega),map_inv,mul_one,mul_inv_cancel]

variable (F : I → C) [HasBiproduct F] (w : Fin n → I) (S : C)

theorem colored_period (c : stabilizer w) (hc : c.val ∈ twoStrandTwists n) :
    multiplicityAction w ℂ F S (c ^ ribbonTwistLevel r) = 1 := by
  apply LinearMap.ext
  intro v
  apply inclusion_injective w ℂ F S
  rw [intertwine]
  change _ ≫ (action (⨁ F) (𝟙_ C) n (c.val ^ ribbonTwistLevel r)).asIso.hom = _
  rw [pair_twist_period r _ _ hc]
  exact Category.comp_id _

end CatLib.Frobenius.ColoredBraid
