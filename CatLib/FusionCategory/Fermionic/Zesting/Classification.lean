/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:55:30 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Marked
public import CatLib.FusionCategory.Fermionic.Torsor
public import CatLib.FusionCategory.Fermionic.UnitarySixteen
public import CatLib.FusionCategory.Fermionic.HilbertExtension

/-! # Central charges and the eight-step action inside the sixteen-fold way

The multiplicative central charge of a positive closure transforms by a
primitive sixteenth root along the Ising cycle. This detects the marking,
and identifies the original zesting operation with translation by two.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest.Marked
open CategoryTheory FusionCenter
variable {B : SuperWitt.Model ℂ}

open TensorCategory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- A unitary modular extension gives a marked target equipped with
the C*-norms determined by its dagger. -/
def ofModularExtension (U : ModularExtension B.C) : Marked B := by
  let := U.isFusion
  let := U.daggerCategory
  let := U.daggerLinear
  let := U.isUnitaryModular
  let := IsUnitaryFusion.admitsCStarNorm U.carrier
  let c := AdmitsCStarNorm.toCStarCategory U.carrier
  let E : Extension B := U.toMinimal
  exact ⟨E.X,E.i,E.minimal,⟨c,inferInstanceAs (UnitaryMonoidalCategory U.carrier)⟩⟩

/-- Marked targets up to braided equivalence give the usual unitary
modular extension quotient, even when it is empty. -/
def mextEquiv (B : SuperWitt.Model ℂ) : Mext B.C ≃ Classes B :=
  Equiv.ofBijective (Quotient.map (ofModularExtension (B := B)) (fun U V h =>
    Mext.mk_eq_iff.mp (show U.cls = V.cls from Quotient.sound h))) (by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro U V h
      exact Mext.mk_eq_iff.mpr (Quotient.exact h)
    · intro y
      induction y using Quotient.ind with
      | _ M =>
        obtain ⟨c,u⟩ := M.unitary
        let U := ModularExtension.ofUnitary M.i.F M.toExtension.isMinimalExtension
        exact ⟨U.cls,Quotient.sound (LinearBraidedEquivalence.Over.refl _)⟩)

@[simp] theorem forget_mextEquiv (x : Mext B.C) :
    forget (mextEquiv B x) = Mext.forget x := by
  induction x using Quotient.ind
  rfl

theorem nonempty_iff (B : SuperWitt.Model ℂ) :
    Nonempty (Marked B) ↔ Nonempty (UnitaryModel B.C) := by
  let := AdmitsFusion.ofExisting ℂ B.C
  rw [← Mext.nonempty_iff (B := B.C) ⟨B.base⟩]
  constructor
  · exact fun ⟨M⟩ => ⟨(mextEquiv B).symm M.cls⟩
  · rintro ⟨x⟩
    obtain ⟨U,_⟩ := Quotient.exists_rep x
    exact ⟨ofModularExtension U⟩

/-- The marked unitary targets cover all algebraic classes precisely
when the base admits a Hilbert presentation. -/
theorem forget_bijective_iff (B : SuperWitt.Model ℂ) :
    Function.Bijective (forget (B := B)) ↔ Nonempty (UnitaryModel B.C) := by
  let := AdmitsFusion.ofExisting ℂ B.C
  have e : (forget (B := B)) ∘ mextEquiv B = Mext.forget :=
    funext fun x => forget_mextEquiv x
  rw [← (mextEquiv B).bijective_comp, e]
  exact Mext.forget_bijective_iff ⟨B.base⟩

/-- Every algebraic class has a positive unitary representative as soon as
one does. No choice of a dagger on the base is required. -/
theorem forget_surjective (M : Marked B) :
    Function.Surjective (forget (B := B)) :=
  ((forget_bijective_iff B).mpr ((nonempty_iff B).mp ⟨M⟩)).surjective

/-- The unitary structure and positive ribbon add no further labels. -/
def classesEquiv (M : Marked B) : Classes B ≃ Extension.Classes B :=
  Equiv.ofBijective forget ⟨forget_injective, M.forget_surjective⟩

theorem card (M : Marked B) : Nat.card (Classes B) = 16 :=
  (Nat.card_congr M.classesEquiv).trans (Extension.card B)

theorem charge_shift {x y : Classes B} {n : ZMod 16} (h : forget y = n +ᵥ forget x) :
    invariant y = invariant x * Ising.ζ ^ n.val := by
  induction x using Quotient.ind with | _ M => ?_
  induction y using Quotient.ind with | _ N => ?_
  obtain ⟨Y,p,c⟩ := representatives n.val
  have e : Witt.classOf N.X = Witt.classOf M.X + Witt.classOf Y := by
    rw [c]
    exact (congrArg Extension.witt h).trans (Extension.witt_vadd _ _)
  let := SimpleClass.fintype ℂ M.X.C
  let := SimpleClass.fintype ℂ N.X.C
  change N.scalar = M.scalar * _
  rw [N.scalar_eq, M.scalar_eq]
  exact shift_charge p e M.pos N.pos

/-- Central charge determines the relative Ising exponent. -/
theorem charge_shift_iff (x y : Classes B) (n : ZMod 16) :
    invariant y = invariant x * Ising.ζ ^ n.val ↔ forget y = n +ᵥ forget x := by
  refine ⟨fun h => ?_, charge_shift⟩
  let m : ZMod 16 := forget y -ᵥ forget x
  have hm : forget y = m +ᵥ forget x := (vsub_vadd _ _).symm
  have e := mul_left_cancel₀ (invariant_ne x) ((charge_shift hm).symm.trans h)
  have eq : m = n := ZMod.val_injective 16 (Ising.ζ_primitive.pow_inj m.val_lt n.val_lt e)
  exact eq ▸ hm

theorem invariant_injective : Function.Injective (invariant (B := B)) := by
  intro x y h
  apply forget_injective
  simpa using (charge_shift_iff y x 0).mp (by simpa using h)

theorem phase_eq : (phase : ℂ) = Ising.ζ ^ 2 := by
  change Complex.exp _ = Complex.exp _ ^ 2
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

theorem forget_zest (x : Classes B) : forget (zest x) = (2 : ZMod 16) +ᵥ forget x := by
  rw [← charge_shift_iff, invariant_zest, phase_eq, mul_comm, show (2 : ZMod 16).val = 2 by decide]

theorem forget_iterate (n : ℕ) (x : Classes B) :
    forget (zest^[n] x) = (2 * (n : ZMod 16)) +ᵥ forget x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', forget_zest, ih, ← add_vadd, Nat.cast_succ, mul_add,
      mul_one, add_comm]

end CatLib.Fermionic.Zest.Marked
