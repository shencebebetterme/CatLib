/-
Adapted from PaperLib.CategoryTheory.Monoidal.TambaraYamagami (e40841e3).
Released under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import CatLib.Models.TambaraYamagami.Symbols
public import CatLib.TensorCategory.Recoupling.Pentagon
import Mathlib.Tactic.LinearCombination

/-! # The pentagon criterion for normalized Tambara–Yamagami coefficients -/

@[expose] public section

namespace CatLib.TambaraYamagami

open CatLib.Recoupling

/-- Trivalent gauge invariance of the bicharacter sector `[F^{grp a, duality, grp b}_{duality}]`:
the gauge factor cancels identically for every `u`. -/
theorem gaugeTransform_tambaraYamagami_grp_duality_grp
    {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (u : Label A → Label A → Label A → kˣ)
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    gaugeTransform u (fSymbol χ τ)
      (.grp a) .duality (.grp b) .duality .duality .duality = ((χ a b : kˣ) : k) := by
  have hunit : u (.grp a) .duality .duality * u .duality (.grp b) .duality *
      (u .duality (.grp b) .duality * u (.grp a) .duality .duality)⁻¹ = 1 :=
    Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel)
  rw [gaugeTransform_apply, hunit, Units.val_one, one_mul,
    fSymbol_grp_duality_grp_duality]

/-- Trivalent gauge invariance of `[F^{duality, duality, duality}_{duality}]_{grp 0, grp 0} = τ`
under any unit-normalized trivalent gauge `u` (`u (grp 0) D D = 1`, `u D (grp 0) D = 1`) and
`χ 0 0 = 1`. -/
theorem gaugeTransform_tambaraYamagami_duality_zero
    {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (u : Label A → Label A → Label A → kˣ)
    (χ : A → A → kˣ) (τ : k)
    (huL : u (.grp 0) .duality .duality = 1) (huR : u .duality (.grp 0) .duality = 1)
    (hχ0 : χ 0 0 = 1) :
    gaugeTransform u (fSymbol χ τ)
      .duality .duality .duality .duality (.grp 0) (.grp 0) = τ := by
  simp [gaugeTransform_apply, huL, huR, hχ0]

private lemma fusion_grp_grp_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {a b : A} {z : Label A} :
    fusion (.grp a) (.grp b) z ≠ 0 ↔ z = .grp (a + b) := by
  cases z <;> simp [eq_comm]

private lemma fusion_grp_duality_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {a : A} {z : Label A} :
    fusion (.grp a) .duality z ≠ 0 ↔ z = .duality := by cases z <;> simp

private lemma fusion_duality_grp_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {b : A} {z : Label A} :
    fusion .duality (.grp b) z ≠ 0 ↔ z = .duality := by cases z <;> simp

private lemma fusion_duality_duality_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {z : Label A} :
    fusion .duality .duality z ≠ 0 ↔ ∃ c : A, z = .grp c := by cases z <;> simp

private lemma grp_inj_eq {A : Type*} {a b : A}
    (h : (Label.grp a) = .grp b) : a = b := by injection h

private lemma isParameterPair_of_pentagon {A k : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] [Field k] {χ : A → A → kˣ} {τ : k}
    (hnorm : ∀ a : A, χ 0 a = 1 ∧ χ a 0 = 1)
    (hpent : SatisfiesPentagon fusion (fSymbol χ τ)) :
    IsParameterPair χ τ := by
  have haddL : ∀ a₁ a₂ b : A, χ (a₁ + a₂) b = χ a₁ b * χ a₂ b := fun a₁ a₂ b ↦ by
    have hp := hpent (.grp a₁) (.grp a₂) .duality (.grp b) .duality
      (.grp (a₁ + a₂)) .duality .duality .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]] at hp
    exact Units.ext (by simpa using hp)
  have haddR : ∀ a b₁ b₂ : A, χ a (b₁ + b₂) = χ a b₁ * χ a b₂ := fun a b₁ b₂ ↦ by
    have hp := hpent (.grp a) .duality (.grp b₁) (.grp b₂) .duality
      .duality .duality (.grp (b₁ + b₂)) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]] at hp
    exact Units.ext (by simpa using hp)
  have hsymm : ∀ a b : A, χ a b = χ b a := fun a b ↦ by
    have hp := hpent (.grp a) .duality (.grp b) .duality (.grp a)
      .duality .duality .duality (.grp 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]] at hp
    have hF1 : fSymbol χ τ (.grp a) .duality .duality (.grp a)
        .duality (.grp 0) = 1 := by
      simpa using fSymbol_grp_duality_duality_grp χ τ a a
    rw [fSymbol_duality_grp_duality_grp, hF1,
      fSymbol_grp_duality_grp_duality,
      fSymbol_duality_grp_duality_grp, (hnorm b).2] at hp
    exact (Units.ext (by simpa using hp)).symm
  have hfour : ∀ c : A,
      (if (0 : A) = c then (1 : k) else 0) = τ ^ 2 * ∑ m : A, ((χ m c : kˣ) : k) := fun c ↦ by
    have hp := hpent .duality .duality .duality .duality (.grp c)
      (.grp 0) .duality (.grp 0) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_label] at hp
    simp only [fSymbol_duality_four_grp_duality, zero_mul, add_zero,
      fSymbol_duality_four_grp_grp, fSymbol_duality_grp_duality_grp,
      (hnorm _).1, (hnorm _).2, inv_one, Units.val_one, mul_one] at hp
    have hL : fSymbol χ τ (.grp 0) .duality .duality (.grp c) .duality (.grp 0) *
        fSymbol χ τ .duality .duality (.grp 0) (.grp c) (.grp 0) .duality =
        if (0 : A) = c then 1 else 0 := by
      by_cases hc : (0 : A) = c <;> simp [fSymbol, hc]
    rw [hL] at hp; rw [hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcard : (Fintype.card A : k) * τ ^ 2 = 1 := by
    have h0 := hfour 0
    simp only [↓reduceIte, (hnorm _).2, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h0
    linear_combination -h0
  refine { toIsSymmetricBicharacter := ⟨haddL, haddR, hsymm⟩, card_mul_sq := hcard,
           eq_zero_of_forall_eq_one := fun a ha ↦ ?_ }
  by_contra ha0
  have hc := hfour a
  have hma : ∀ m : A, ((χ m a : kˣ) : k) = 1 := fun m ↦ by rw [hsymm m a, ha m]; rfl
  simp only [Ne.symm ha0, ↓reduceIte, hma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hc
  rw [mul_comm, hcard] at hc
  exact zero_ne_one hc

private lemma pentagon_grp_left {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [CommRing k] {χ : A → A → kˣ} [IsSymmetricBicharacter χ] (τ : k) (a : A)
    (x₂ x₃ x₄ x₅ p q r t : Label A)
    (hp : fusion (.grp a) x₂ p ≠ 0)
    (hq : fusion p x₃ q ≠ 0) (hx₅ : fusion q x₄ x₅ ≠ 0)
    (hr : fusion x₃ x₄ r ≠ 0) (ht : fusion x₂ r t ≠ 0)
    (htx₅ : fusion (.grp a) t x₅ ≠ 0) :
    fSymbol χ τ p x₃ x₄ x₅ q r * fSymbol χ τ (.grp a) x₂ r x₅ p t =
      ∑ u : Label A, fSymbol χ τ (.grp a) x₂ x₃ q p u *
        fSymbol χ τ (.grp a) u x₄ x₅ q t *
        fSymbol χ τ x₂ x₃ x₄ t u r := by
  cases x₂ <;> cases x₃ <;> cases x₄
  · rename_i b c d
    rw [fusion_grp_grp_ne_zero] at hp hr; subst hp hr
    rw [fusion_grp_grp_ne_zero] at hq ht; subst hq ht
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [sum_eq_grp (b + c) _ (by simp [fSymbol]) fun m hm ↦ by
      simp [fSymbol, Ne.symm hm]]
    have h1 : a + (b + (c + d)) = a + b + c + d := by abel
    have h2 : a + b + (c + d) = a + b + c + d := by abel
    have h3 : a + (b + c) = a + b + c := by abel
    have h4 : b + c + d = b + (c + d) := by abel
    simp [fSymbol, h1, h2, h3, h4]
  · rename_i b c
    rw [fusion_grp_grp_ne_zero] at hp; subst hp
    rw [fusion_grp_grp_ne_zero] at hq; subst hq
    rw [fusion_grp_duality_ne_zero] at hx₅ hr; subst hx₅ hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_eq_grp (b + c) _ (by simp [fSymbol]) fun m hm ↦ by
      simp [fSymbol, Ne.symm hm]]
    simp [fSymbol, add_assoc]
  · rename_i b d
    rw [fusion_grp_grp_ne_zero] at hp; subst hp
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hx₅ hr; subst hx₅ hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    simp [IsSymmetricBicharacter.map_add_left (χ := χ)]
  · rename_i b
    rw [fusion_grp_grp_ne_zero] at hp; subst hp
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨e, rfl⟩
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at ht; subst ht
    have he := grp_inj_eq (fusion_grp_grp_ne_zero.mp htx₅); subst he
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    have hab : a + b + r₀ = a + (b + r₀) := by abel
    simp [fSymbol, hab]
  · rename_i c d
    rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_grp_grp_ne_zero] at hr; subst hr
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    simp [IsSymmetricBicharacter.map_add_right (χ := χ)]
  · rename_i c
    rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨e, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hr; subst hr
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    have he := grp_inj_eq (fusion_grp_grp_ne_zero.mp htx₅); subst he
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    have hF1 : fSymbol χ τ (.grp a) .duality .duality (.grp (a + t₀))
        .duality (.grp t₀) = 1 := by
      simpa using fSymbol_grp_duality_duality_grp χ τ a (a + t₀)
    rw [fSymbol_duality_grp_duality_grp, hF1,
      fSymbol_grp_duality_grp_duality,
      fSymbol_duality_grp_duality_grp, mul_one, mul_one,
      IsSymmetricBicharacter.symm (χ := χ) a c,
      ← Units.val_mul, ← IsSymmetricBicharacter.map_add_right (χ := χ)]
  · rename_i d
    rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_duality_grp_ne_zero] at hr; subst hr
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    have hqt : t₀ = q₀ - a + d := by
      have h := grp_inj_eq (fusion_grp_grp_ne_zero.mp htx₅)
      have hs := eq_sub_of_add_eq' h.symm
      abel_nf at hs ⊢; exact hs
    subst hqt
    rw [sum_eq_grp (q₀ - a) _ (by simp [fSymbol]) fun m hm ↦ by
      have hne : a + m ≠ q₀ := fun h ↦ hm (eq_sub_of_add_eq' h)
      have h0 : fSymbol χ τ (.grp a) .duality .duality
          (.grp q₀) .duality (.grp m) = 0 := by simp [fSymbol, hne]
      simp [h0]]
    have hqa : a + (q₀ - a) = q₀ := by abel
    have hqad : a + (q₀ - a + d) = q₀ + d := by abel
    simp [fSymbol, hqa, hqad]
  · rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hx₅; subst hx₅
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_eq_grp (q₀ - a) _ (by simp [fSymbol]) fun m hm ↦ by
      have hne : a + m ≠ q₀ := fun h ↦ hm (eq_sub_of_add_eq' h)
      have h0 : fSymbol χ τ (.grp a) .duality .duality
          (.grp q₀) .duality (.grp m) = 0 := by simp [fSymbol, hne]
      simp [h0]]
    have hF1 := fSymbol_grp_duality_duality_grp χ τ a q₀
    have hqa : a + (q₀ - a) = q₀ := by abel
    have hF2 : fSymbol χ τ (.grp a) (.grp (q₀ - a)) .duality
        .duality (.grp q₀) .duality = 1 := by
      simpa [hqa] using fSymbol_grp_grp_duality χ τ a (q₀ - a)
    rw [fSymbol_duality_four_grp_grp,
      fSymbol_grp_duality_grp_duality, hF1, hF2,
      fSymbol_duality_four_grp_grp, one_mul, one_mul]
    have hunit : (χ (q₀ - a) r₀)⁻¹ = (χ q₀ r₀)⁻¹ * χ a r₀ := by
      rw [IsSymmetricBicharacter.map_sub_left (χ := χ)]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    rw [hunit, Units.val_mul]; ring

private lemma pentagon_duality_left {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Field k] {χ : A → A → kˣ} {τ : k} [IsParameterPair χ τ]
    (x₂ x₃ x₄ x₅ p q r t : Label A)
    (hp : fusion .duality x₂ p ≠ 0)
    (hq : fusion p x₃ q ≠ 0) (hx₅ : fusion q x₄ x₅ ≠ 0)
    (hr : fusion x₃ x₄ r ≠ 0) (ht : fusion x₂ r t ≠ 0) :
    fSymbol χ τ p x₃ x₄ x₅ q r * fSymbol χ τ .duality x₂ r x₅ p t =
      ∑ u : Label A, fSymbol χ τ .duality x₂ x₃ q p u *
        fSymbol χ τ .duality u x₄ x₅ q t *
        fSymbol χ τ x₂ x₃ x₄ t u r := by
  cases x₂ <;> cases x₃ <;> cases x₄
  · rename_i b c d
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_grp_grp_ne_zero] at hr; subst hr
    rw [fusion_grp_grp_ne_zero] at ht; subst ht
    rw [sum_eq_grp (b + c) _ (by simp [fSymbol]) fun m hm ↦ by
      simp [fSymbol, Ne.symm hm]]
    simp [fSymbol, add_assoc]
  · rename_i b c
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨e, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hr; subst hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_eq_grp (b + c) _ (by simp [fSymbol]) fun m hm ↦ by
      simp [fSymbol, Ne.symm hm]]
    simp [IsSymmetricBicharacter.map_add_left (χ := χ), mul_comm]
  · rename_i b d
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_duality_grp_ne_zero] at hr; subst hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    have hF1 : fSymbol χ τ .duality .duality (.grp d)
        (.grp (q₀ + d)) (.grp q₀) .duality = 1 := by
      simpa using fSymbol_duality_duality_grp_grp χ τ d (q₀ + d)
    simp [hF1, IsSymmetricBicharacter.map_add_right (χ := χ)]
  · rename_i b
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hx₅; subst hx₅
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at ht; subst ht
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    have hF1 : fSymbol χ τ (.grp b) .duality .duality
        (.grp (b + r₀)) .duality (.grp r₀) = 1 := by
      simpa using fSymbol_grp_duality_duality_grp χ τ b (b + r₀)
    rw [fSymbol_duality_four_grp_grp, fSymbol_duality_grp_grp,
      fSymbol_duality_grp_duality_grp,
      fSymbol_duality_four_grp_grp, hF1, mul_one, mul_one]
    have hunit : (χ q₀ (b + r₀))⁻¹ = (χ b q₀)⁻¹ * (χ q₀ r₀)⁻¹ := by
      rw [IsSymmetricBicharacter.map_add_right (χ := χ), IsSymmetricBicharacter.symm (χ := χ) q₀ b]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    have hcancel : ((χ b q₀ : kˣ) : k) * (((χ b q₀)⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hunit, Units.val_mul]
    linear_combination -τ * (((χ q₀ r₀)⁻¹ : kˣ) : k) * hcancel
  · rename_i c d
    rcases fusion_duality_duality_ne_zero.mp hp with ⟨p₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hq hr; subst hq hr
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    have hassoc : p₀ + (c + d) = p₀ + c + d := by abel
    simp [fSymbol, hassoc]
  · rename_i c
    rcases fusion_duality_duality_ne_zero.mp hp with ⟨p₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hq; subst hq
    rw [fusion_grp_duality_ne_zero] at hx₅ hr; subst hx₅ hr
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    rw [sum_eq_duality _ fun m ↦ by simp [fSymbol]]
    have hF1 : fSymbol χ τ .duality .duality (.grp c)
        (.grp (p₀ + c)) (.grp p₀) .duality = 1 := by
      simpa using fSymbol_duality_duality_grp_grp χ τ c (p₀ + c)
    rw [fSymbol_grp_grp_duality, fSymbol_duality_four_grp_grp,
      hF1, fSymbol_duality_four_grp_grp,
      fSymbol_duality_grp_duality_grp, one_mul, one_mul]
    have hunit : (χ (p₀ + c) t₀)⁻¹ * χ c t₀ = (χ p₀ t₀)⁻¹ := by
      rw [IsSymmetricBicharacter.map_add_left (χ := χ)]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    rw [mul_assoc, ← Units.val_mul, hunit]
  · rename_i d
    rcases fusion_duality_duality_ne_zero.mp hp with ⟨p₀, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hr; subst hr
    rw [fusion_duality_grp_ne_zero] at hx₅; subst hx₅
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    rw [sum_eq_grp (t₀ - d) _ (by simp [fSymbol]) fun m hm ↦ by
      have hne : m + d ≠ t₀ := fun h ↦ hm (eq_sub_of_add_eq h)
      have h0 : fSymbol χ τ .duality (.grp m) (.grp d)
          .duality .duality (.grp t₀) = 0 := by simp [fSymbol, hne]
      simp [h0]]
    have hF1 : fSymbol χ τ .duality (.grp (t₀ - d)) (.grp d)
        .duality .duality (.grp t₀) = 1 := by
      simpa [sub_add_cancel] using fSymbol_duality_grp_grp χ τ (t₀ - d) d
    have hF2 := fSymbol_duality_duality_grp_grp χ τ d t₀
    rw [fSymbol_grp_duality_grp_duality,
      fSymbol_duality_four_grp_grp,
      fSymbol_duality_four_grp_grp, hF1, hF2, mul_one, mul_one]
    have hunit : (χ p₀ (t₀ - d))⁻¹ = χ p₀ d * (χ p₀ t₀)⁻¹ := by
      rw [IsSymmetricBicharacter.map_sub_right (χ := χ)]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    rw [hunit, Units.val_mul]; ring
  · rcases fusion_duality_duality_ne_zero.mp hp with ⟨e, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨c, rfl⟩
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_label]
    simp only [fSymbol_duality_four_grp_duality, zero_mul, add_zero,
      fSymbol_duality_four_grp_grp, fSymbol_duality_grp_duality_grp]
    have hL : fSymbol χ τ (.grp e) .duality .duality (.grp c) .duality (.grp r₀) *
        fSymbol χ τ .duality .duality (.grp r₀) (.grp c) (.grp e) .duality =
        if e + r₀ = c then 1 else 0 := by
      by_cases her : e + r₀ = c <;> simp [fSymbol, her]
    have hR : ∑ m : A, (τ * (((χ e m)⁻¹ : kˣ) : k)) * ((χ m c : kˣ) : k) *
          (τ * (((χ m r₀)⁻¹ : kˣ) : k)) =
        τ ^ 2 * ∑ m : A, ((χ m (c - e - r₀) : kˣ) : k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hch : χ m (c - e - r₀) = (χ e m)⁻¹ * χ m c * (χ m r₀)⁻¹ := by
        rw [IsSymmetricBicharacter.map_sub_right (χ := χ),
          IsSymmetricBicharacter.map_sub_right (χ := χ),
          IsSymmetricBicharacter.symm (χ := χ) e m]
        exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
      rw [hch, Units.val_mul, Units.val_mul]; ring
    rw [hL, hR, sum_bicharacter_left_eq_ite]
    by_cases her : e + r₀ = c
    · have h0 : c - e - r₀ = 0 := by rw [← her]; abel
      simp [her, h0, mul_comm, IsParameterPair.card_mul_sq (χ := χ) (τ := τ)]
    · have h0 : c - e - r₀ ≠ 0 := fun h ↦ her (by
        have h1 : c - e = r₀ := sub_eq_zero.mp h
        have h2 : c = r₀ + e := eq_add_of_sub_eq h1
        rw [h2, add_comm])
      simp [her, h0]

/-- **Tambara–Yamagami Pentagon Coherence Theorem**: for a unit-normalized pairing
`χ : A → A → kˣ` (`χ 0 a = 1` and `χ a 0 = 1`) and scalar `τ : k` over a finite additive
commutative group `A` and field `k`, `fSymbol χ τ` satisfies the Moore–Seiberg
pentagon equation if and only if `(χ, τ)` is a Tambara–Yamagami pair. -/
theorem pentagon_iff {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Field k] (χ : A → A → kˣ) (τ : k) (hnorm : ∀ a : A, χ 0 a = 1 ∧ χ a 0 = 1) :
    SatisfiesPentagon fusion (fSymbol χ τ) ↔
      IsParameterPair χ τ :=
  ⟨isParameterPair_of_pentagon hnorm, fun hpair ↦ by
    intro x₁ x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅
    cases x₁ with
    | grp a => exact pentagon_grp_left τ a x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅
    | duality => exact pentagon_duality_left x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht⟩

end CatLib.TambaraYamagami
