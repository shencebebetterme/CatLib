/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:32:55 +08:00
-/
module

public import CatLib.Modular.Transitive.Signs

/-! # Comparison with the even alcove at odd level -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open AddChar SlTwo
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k p : ℕ} [Fact p.Prime]

def index (p k : ℕ) (i : Fin (k/2+1)) : ZMod p := (evenWeight k i).val+1

theorem index_val (kp : k+2 = p) (i : Fin (k/2+1)) :
    (index p k i).val = 2*i.val+1 := by
  have e : index p k i = (↑(2*i.val+1):ZMod p) := by simp [index,evenWeight]
  rw [e,ZMod.val_natCast_of_lt (by omega)]

theorem index_ne (kp : k+2 = p) (i : Fin (k/2+1)) : index p k i ≠ 0 := by
  rw [← ZMod.val_ne_zero,index_val kp]
  omega

theorem index_inj (kp : k+2 = p) (hk : 3 ≤ k) :
    Function.Injective (fun i => index p k i ^ 2) := by
  intro i j eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · have e := congrArg ZMod.val h
    rw [index_val kp,index_val kp] at e
    exact Fin.ext (by omega)
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let : NeZero (index p k j) := ⟨index_ne kp _⟩
  have e := congrArg ZMod.val h
  rw [ZMod.val_neg_of_ne_zero,index_val kp,index_val kp] at e
  obtain ⟨m,hm⟩ := odd
  omega

variable {I : Type*} [Fintype I] {u : I} {x : I → ZMod p}

theorem SquareLabels.alcove (h : SquareLabels u x) (kp : k+2 = p) (hk : 3 ≤ k) :
    ∃ e : Fin (k/2+1) ≃ I, e 0 = u ∧ ∀ i, x (e i) = index p k i ^ 2 := by
  choose f hf using fun i => h.hit (Units.mk0 _ (index_ne kp i))
  have inj : Function.Injective f := by
    intro i j e
    exact index_inj kp hk ((hf i).symm.trans ((congrArg x e).trans (hf j)))
  have rank : p = 1+2*Fintype.card I := by exact_mod_cast h.rank
  have card : Fintype.card (Fin (k/2+1)) = Fintype.card I := by rw [Fintype.card_fin];omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩)
  refine ⟨e,h.inj ?_,hf⟩
  change x (f 0) = x u
  rw [hf,h.unit,Units.val_mk0]
  simp [index,evenWeight]

theorem even_comparison (hk : 3 ≤ k) (kp : k+2 = p)
    (ψ : AddChar (ZMod p) ℂ) (prim : IsPrimitiveRoot (ψ 1) p)
    (two : (2:ZMod p) ≠ 0) (a : Fin (k/2+1) → Fin (k/2+1) → Fin (k/2+1) → ℕ)
    (d : Fin (k/2+1) → ℂ) (hd : ∀ i j, d i * d j = ∑ l, (a i j l:ℂ)*d l)
    (sq : ∀ i, (d i * sine ψ 1)^2 = sine ψ (index p k i)^2)
    (lin : LinearIndependent ℤ d) : a = evenTable k ∧ d = q ψ k := by
  have eq (i : Fin (k/2+1)) : q ψ k i ^ 2 = d i ^ 2 := by
    change (sine ψ (index p k i) / sine ψ 1)^2 = _
    rw [div_pow,← sq,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (sine_ne prim two one_ne_zero))]
  obtain ⟨table,s,sign,e,mul⟩ := recover a (evenTable k) d (q ψ k) hd (even_character ψ kp) eq lin
  exact ⟨table,funext fun i => by rw [e,even_sign hk s sign mul i,one_smul]⟩

end CatLib.Transitive
