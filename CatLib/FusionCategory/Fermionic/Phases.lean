/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:25:32 +08:00
-/
module

public import CatLib.Models.Ising.WittClass

/-! # Sixteen distinct Witt classes represented in dimension four -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {X Y : Witt.Model ℂ} {a b : ℂ}

theorem charge_injective (x : FermionicFour X a) (y : FermionicFour Y b) :
    classOf X = classOf Y ↔ a = b := by
  constructor
  · intro h
    let := SimpleClass.fintype ℂ X.C
    let := SimpleClass.fintype ℂ Y.C
    obtain ⟨r,hr,er⟩ := x.ribbon
    obtain ⟨s,hs,es⟩ := y.ribbon
    exact er.symm.trans ((charge_eq_of_class_eq h hr hs).trans es)
  · rintro rfl
    exact x.class_eq y

theorem generator : FermionicFour Ising.model Ising.ζ := by
  have h : Ising.SpinData Ising.model (Ising.dimension 2) Ising.ζ := by
    simpa only [Ising.signedTwist, Ising.spinSign, Bool.false_and, Bool.false_eq_true,
      ite_false, Units.val_one, one_mul, Ising.twist_spin] using Ising.spinData false
  exact h.fermionicFour Ising.fermionModel

/-- Positive powers have fermionic representatives of dimension four. -/
theorem power (n : ℕ) : ∃ U : Witt.Model ℂ, FermionicFour U (Ising.ζ ^ (n+1)) ∧
    classOf U = (n + 1) • classOf Ising.model := by
  induction n with
  | zero => exact ⟨Ising.model, by simpa using generator, by simp⟩
  | succ n ih =>
    obtain ⟨V,v,e⟩ := ih
    obtain ⟨U,h,d⟩ := v.add generator
    exact ⟨U, by rw [pow_succ]; exact h, by rw [d, e, succ_nsmul _ (n+1)]⟩

theorem period : 16 • classOf Ising.model = 0 := by
  obtain ⟨U,h,e⟩ := power 15
  change FermionicFour U (Ising.ζ ^ 16) at h
  rw [Ising.ζ_primitive.pow_eq_one] at h
  exact e.symm.trans h.class_zero

theorem representatives (n : ℕ) : ∃ U : Witt.Model ℂ, FermionicFour U (Ising.ζ ^ n) ∧
    classOf U = n • classOf Ising.model := by
  cases n with
  | succ n => exact power n
  | zero =>
    obtain ⟨U,h,e⟩ := power 15
    change FermionicFour U (Ising.ζ ^ 16) at h
    rw [Ising.ζ_primitive.pow_eq_one] at h
    exact ⟨U, by simpa using h, by rw [zero_smul]; exact h.class_zero⟩

theorem distinct : Function.Injective (fun i : Fin 16 => i.val • classOf Ising.model) := by
  intro i j e
  obtain ⟨X,x,ex⟩ := representatives i.val
  obtain ⟨Y,y,ey⟩ := representatives j.val
  exact Fin.ext (Ising.ζ_primitive.pow_inj i.isLt j.isLt
    ((charge_injective x y).mp (ex.trans (e.trans ey.symm))))

end CatLib.Fermionic
