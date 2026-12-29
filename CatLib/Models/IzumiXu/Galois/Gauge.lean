/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:10:51 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Radicand
public import CatLib.Models.IzumiXu.Galois.Inversion
import CatLib.FusionCategory.FusionMultiplicity.RelabelSupport

/-! # Tensor comparison when the radical changes sign

The dual label permutation is monoidal between the two recouplings
after the two explicit changes of trivalent bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity FusionTable TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Coeff
variable (s : Branch) (σ : ℂ ≃+* ℂ)

private theorem signed (x : R) (a b c p q r : Label) :
    σ (value s (changeSign (negative a b c != negative p q r) x)) / 72 =
      σ (value s x) / 72 * ((sign a b c : ℂ) * sign p q r) := by
  have neg : value s (-x) = -(value s x) := by
    rw [eq_neg_iff_add_eq_zero,← value_add,neg_add_cancel,value_zero]
  cases u : negative a b c <;> cases v : negative p q r <;>
    simp [sign,changeSign,u,v,neg,neg_div]

private theorem permuted_entry (a b c d x y : Label) (i j l m : Fin s.mult)
    (hi : (rules s).allows a b x i) (hj : (rules s).allows x c d j)
    (hl : (rules s).allows b c y l) (hm : (rules s).allows a y d m) :
    ((permutation s).gauge ℂ • coefficients s σ).F (dual a) (dual b) (dual c) (dual d)
      (dual x,i,j) (dual y,l,m) =
      σ (value s (numerator s (dual a) (dual b) (dual c) (dual d) (dual x)
        (reverse i) (reverse j) (dual y) (reverse l) (reverse m))) / 72 := by
  have valid (a b c : Label) (t : Fin s.mult) (h : (rules s).allows a b c t) :
      (rules s).allows (dual a) (dual b) (dual c)
        ((permutation s).perm (dual a) (dual b) (dual c) t) :=
    ((permutation s).allows _ _ _ _).mp (((invert s).allows _ _ _ _).trans h)
  rw [Rules.SlotPermutation.entry,entry]
  simp only [VariableSlots.supported,Rules.leftValid,Rules.rightValid,valid _ _ _ _ hi,
    valid _ _ _ _ hj,valid _ _ _ _ hl,valid _ _ _ _ hm,Bool.and_self,true_and,ite_true,
    perm_val _ _ _ _ _ hi,perm_val _ _ _ _ _ hj,perm_val _ _ _ _ _ hl,perm_val _ _ _ _ _ hm]

variable {s σ} {τ : ℂ ≃+* ℂ}

theorem preserves (h : parameter s σ = parameter s τ)
    (ne : σ (radical s) = -τ (radical s)) :
    (invert s).Preserves ((rules s).scalarGauge sign • coefficients s τ)
      ((permutation s).gauge ℂ • coefficients s σ) := by
  apply Rules.Relabel.preserves_of_valid
  rintro a b c d ⟨x,i,j⟩ ⟨y,l,m⟩ left right
  obtain ⟨hi,hj⟩ : (rules s).allows a b x i ∧ (rules s).allows x c d j :=
    (Bool.and_eq_true _ _).mp left
  obtain ⟨hl,hm⟩ : (rules s).allows b c y l ∧ (rules s).allows a y d m :=
    (Bool.and_eq_true _ _).mp right
  change ((permutation s).gauge ℂ • coefficients s σ).F (dual a) (dual b) (dual c) (dual d)
    (dual x,i,j) (dual y,l,m) = _
  rw [permuted_entry s σ _ _ _ _ _ _ _ _ _ _ hi hj hl hm]
  apply mul_right_cancel₀ (mul_ne_zero (scale_ne s b c y l) (scale_ne s a y d m))
  have e := (coefficients s τ).scalarGauge_entry sign a b c d (x,i,j) (y,l,m)
  refine Eq.trans ?_ e.symm
  simp only [scale_eq _ _ _ _ _ hi,scale_eq _ _ _ _ _ hj,scale_eq _ _ _ _ _ hl,
    scale_eq _ _ _ _ _ hm,entry,VariableSlots.supported,left,right,and_self,ite_true]
  have ch := changes s a b c d x y ⟨i,of_decide_eq_true hi⟩ ⟨j,of_decide_eq_true hj⟩
    ⟨l,of_decide_eq_true hl⟩ ⟨m,of_decide_eq_true hm⟩
  have eq := congrArg (fun z => σ (value s z) / 72) ch
  dsimp only at eq
  rw [signed,signed,← value_flip h.symm (by rw [ne,neg_neg]),
    mul_comm _ ((sign a b x : ℂ) * sign x c d)] at eq
  exact eq

end CatLib.IzumiXu.Galois
