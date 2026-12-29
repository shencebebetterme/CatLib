/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:20:07 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Parity
public import CatLib.FusionCategory.Fermionic.Zesting.Reverse

/-! # The odd hexagon fixes the sign of the associator in (3.3) -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {f : C}


def phase : ℂˣ := Units.mk0 (Complex.exp (Real.pi / 4 * Complex.I)) (Complex.exp_ne_zero _)
def printed : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem phase_sq : (phase : ℂ) * phase = Complex.I := by
  unfold phase
  rw [Units.val_mk0,← Complex.exp_add]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1
  ring

theorem corrected_sq : ((-printed : ℂˣ) : ℂ) * ((-printed : ℂˣ) : ℂ) = -1 := by
  rw [Units.val_neg,neg_mul_neg]
  exact Complex.I_mul_I

instance : Gluing (IsFermion (C := C)) where
  weight := -printed
  square h := h.square
  ne_unit h := h.ne_unit
  neutral {f} hf := by
    apply ScalarMonodromy.one_iff.mpr
    change (β_ f f).hom ≫ (β_ f f).hom = _
    simp [hf.crossing]
  crossing hf := by rw [corrected_sq,neg_one_smul,hf.crossing]

theorem phase_relation : (phase : ℂ) * phase = -((-printed : ℂˣ) : ℂ) := by
  rw [phase_sq,Units.val_neg,neg_neg]
  rfl

/-- Keeping the printed i is equivalent to using the inverse crossing
of the first odd input with the gluing object. -/
theorem change_crossing {X : C} (m : ScalarMonodromy (-1 : ℂˣ) f X) :
    (-Complex.I) • (β_ f X).hom = Complex.I • (β_ X f).inv := by
  rw [ScalarMonodromy.iff_braiding.mp m,smul_smul,Units.val_neg,Units.val_one,neg_mul_neg,mul_one]

/-- The reverse hexagon specialized to three identical odd inputs. -/
def ReverseOdd (f X : C) (w : ℂˣ) : Prop :=
  let a := assoc f w true true true X X X
  let b := crossing f phase true true X X
  a.inv ≫ (β_ (tensor f true true X X) X).hom ≫ a.inv =
    X ◁ b.hom ≫ a.inv ≫ b.hom ▷ X

theorem repaired (f X : C) : ReverseOdd f X (-printed) := by
  have h := reverse f (-printed) phase phase_relation corrected_sq true true true X X X
  dsimp only [z11] at h
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id,pair,tensorHom_id,id_tensorHom] at h
  exact h

theorem fail_printed (hf : IsFermion f) (X : C) [Simple X] : ¬ ReverseOdd f X printed := by
  let a := assoc f (-printed) true true true X X X
  have neg : (assoc f printed true true true X X X).inv = -a.inv := by
    simp only [a,assoc,scale,Units.val_inv_eq_inv_val,Units.val_neg,inv_neg,neg_smul,neg_neg]
  let k := a.symm ≪≫ β_ (tensor f true true X X) X ≪≫ a.symm
  have nonzero (U V : C) [Simple U] (n : ¬ IsZero V) : ¬ IsZero (U ⊗ V) := by
    let := faithful_tensorLeft_of_nonzero ℂ U (Simple.not_isZero _)
    intro z
    apply n
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (tensorLeft U).map_injective
    rw [(tensorLeft U).map_id,(tensorLeft U).map_zero]
    exact z.eq_of_src _ _
  let := hf.simple
  have ne : k.hom ≠ 0 := by
    intro e
    apply nonzero X _ (nonzero f _ (nonzero X X (Simple.not_isZero _)))
    apply (IsZero.iff_id_eq_zero _).mpr
    exact k.hom_inv_id.symm.trans (by rw [e,zero_comp])
  intro bad
  have good := repaired f X
  unfold ReverseOdd at bad good
  dsimp only at bad good
  simp only [neg,Preadditive.neg_comp,Preadditive.comp_neg,neg_neg] at bad
  have t : k.hom = -k.hom := bad.trans (congrArg Neg.neg good.symm)
  exact (by norm_num : (1 : ℂ) ≠ -1) (smul_left_injective ℂ ne (by simpa using t))

/-- With the positive crossing and the displayed braiding phase in
Theorem 3.15, (3.3) with w(1,1,1) = i fails in every modular example. -/
theorem sign_obstruction (hf : IsFermion f) (nd : IsMugerNondegenerate C) :
    ∃ i : SimpleClass C, ScalarMonodromy (-1 : ℂˣ) f i.rep ∧
      ¬ ReverseOdd f i.rep printed ∧ ReverseOdd f i.rep (-printed) := by
  obtain ⟨i,h⟩ := exists_odd hf nd
  exact ⟨i,h,fail_printed hf i.rep,repaired _ _⟩

end CatLib.Fermionic.Zest
