/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:03:07 +08:00
-/
module

public import CatLib.Modular.CongruenceCoordinates
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # The finite upper-unipotent action of a complex ribbon fusion category

In the simple basis the upper generator acts by the categorical twists.
Vafa's theorem makes the resulting unitary operator periodic, with exact
period equal to the least common multiple of the individual twist orders.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CongruenceProjection

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C)

local notation "V" => EuclideanSpace ℂ (SimpleClass C)

/-- The common period of the categorical simple twists. -/
def ribbonTwistLevel : ℕ := Finset.univ.lcm fun i : SimpleClass C => orderOf (twistScalar ℂ r i)

theorem ribbonTwistLevel_pos : 0 < ribbonTwistLevel r := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  exact fun i _ => (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)).orderOf_pos.ne'

instance ribbonTwistLevel_neZero : NeZero (ribbonTwistLevel r) :=
  ⟨(ribbonTwistLevel_pos r).ne'⟩

/-- The twist level divides precisely the simultaneous periods. -/
theorem ribbonTwistLevel_dvd_iff (n : ℕ) :
    ribbonTwistLevel r ∣ n ↔ ∀ i, twistScalar ℂ r i ^ n = 1 := by
  constructor
  · intro dvd i
    exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_lcm (Finset.mem_univ i)).trans dvd)
  · intro fixed
    exact Finset.lcm_dvd fun i _ => orderOf_dvd_iff_pow_eq_one.mpr (fixed i)

/-- The unitary diagonal operator on the space of central or ordinary simple
labels, obtained without assuming a modular-group representation. -/
def ribbonTwistOperator : V ≃ₗᵢ[ℂ] V :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => {
    toLinearEquiv := LinearEquiv.smulOfUnit (Vafa.twistUnit ℂ r i)
    norm_map' := fun x => by
      change ‖twistScalar ℂ r i * x‖ = _
      rw [norm_mul,Complex.norm_eq_one_of_pow_eq_one
        ((ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _) i) (ribbonTwistLevel_pos r).ne',one_mul] }

/-- Each coefficient transforms by the corresponding categorical twist power. -/
theorem ribbonTwistOperator_pow_apply (n : ℕ) (w : V) (j : SimpleClass C) :
    (ribbonTwistOperator r ^ n) w j = twistScalar ℂ r j ^ n * w j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul,Function.comp_apply,pow_succ',mul_assoc]
    change twistScalar ℂ r j * ((ribbonTwistOperator r)^n) w j = _
    rw [ih]

theorem ribbonTwistOperator_pow_eq_one_iff (n : ℕ) :
    ribbonTwistOperator r ^ n = 1 ↔ ribbonTwistLevel r ∣ n := by
  rw [ribbonTwistLevel_dvd_iff]
  constructor
  · intro eq i
    have ev := congrArg (fun T : V ≃ₗᵢ[ℂ] V => T (basisVector i) i) eq
    rw [ribbonTwistOperator_pow_apply] at ev
    classical
    simpa [basisVector] using ev
  · intro d
    ext w j
    rw [ribbonTwistOperator_pow_apply,d,one_mul]
    rfl

/-- The categorical upper generator already gives a unitary representation
of the cyclic upper-unipotent subgroup modulo any multiple of its period. -/
def ribbonUnipotentAction (N : ℕ) [NeZero N] (level : ribbonTwistLevel r ∣ N) :
    Multiplicative (ZMod N) →* (V ≃ₗᵢ[ℂ] V) where
  toFun x := ribbonTwistOperator r ^ x.toAdd.val
  map_one' := by change _ ^ (0 : ZMod N).val = _; simp
  map_mul' x y := by
    change _ ^ (x.toAdd + y.toAdd).val = _ ^ x.toAdd.val * _ ^ y.toAdd.val
    rw [← pow_add,ZMod.val_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq ..) ((ribbonTwistOperator_pow_eq_one_iff r N).mpr level)

/-- The upper generator of any compatible congruence representation is
exactly the categorical twist operator. -/
theorem congruence_upper_eq_twist {N : ℕ} [NeZero N] {S : SimpleClass C → SimpleClass C → ℂ}
    (M : CongruenceMatrices (N := N) (twistScalar ℂ r) S) :
    M.action (upper 1) = ribbonTwistOperator r := by
  ext w j
  exact M.upper_coord w j

/-- Every level supporting the prescribed twist action is a multiple of
the categorical twist level. -/
theorem ribbonTwistLevel_dvd_congruenceLevel {N : ℕ} [NeZero N]
    {S : SimpleClass C → SimpleClass C → ℂ}
    (M : CongruenceMatrices (N := N) (twistScalar ℂ r) S) : ribbonTwistLevel r ∣ N := by
  apply (ribbonTwistOperator_pow_eq_one_iff r N).mp
  rw [← congruence_upper_eq_twist r M,← map_pow,CongruenceProjection.upper_pow,one_mul,ZMod.natCast_self]
  have zero : upper (0:ZMod N) = 1 := by
    apply Subtype.ext
    change !![1,0;0,1] = (1 : Matrix (Fin 2) (Fin 2) (ZMod N))
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [zero,map_one]

end CatLib.FusionCenter
