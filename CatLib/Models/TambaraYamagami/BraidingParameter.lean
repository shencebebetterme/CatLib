/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:28:37 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Spectrum
public import CatLib.NumberTheory.PrimitiveRootCount

/-! # Braiding parameters for a Tambara–Yamagami category

The parameters of Siehler's braidings can be written without a choice of
generators. They consist of a quadratic refinement of the bicharacter and
a square root of its normalized Gauss sum. The group must be killed by
two, which also ensures that the inverse refinement has the same polar
form. We use the Gauss sum already defined for lens-space invariants.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open Bicharacter IsSymmetricBicharacter
open scoped ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {A : Type*} [AddCommGroup A] [Fintype A]
    {χ : A → A → ℂˣ} {τ : ℂ}

/-- A generator-free description of the braiding parameters. -/
@[ext] structure BraidingParameter (χ : A → A → ℂˣ) (τ : ℂ) where
  exponent : ∀ a : A, a + a = 0
  q : Refinements χ
  α : ℂ
  square : α ^ 2 = Lens.square χ τ q

/-- Both nonzero square roots specified by a sign and the principal
complex square root. This keeps the model labels independent of the
equation defining the root. -/
def signedRoots {c : ℂ} (hc : c ≠ 0) : ℤˣ ≃ {z : ℂ // z ^ 2 = c} := by
  let r := c ^ (2⁻¹ : ℂ)
  have sq : r ^ 2 = c := Complex.cpow_ofNat_inv_pow c 2
  have hn : r ≠ 0 := fun h => hc (sq.symm.trans (by simp [h]))
  let f : ℤˣ → {z : ℂ // z ^ 2 = c} :=
    fun ε => ⟨(ε.val : ℂ) * r,by rcases Int.units_eq_one_or ε with rfl|rfl <;> simp [sq]⟩
  have cards := Complex.natCard_pow_eq 2 hc
  let := Nat.finite_of_card_ne_zero (cards.trans_ne (by decide))
  apply Equiv.ofBijective f
  apply (Nat.bijective_iff_injective_and_card f).mpr
  exact ⟨fun _ _ h => Units.ext (Int.cast_injective (α:=ℂ)
    (mul_right_cancel₀ hn (congrArg Subtype.val h))),
    by rw [cards,Nat.card_eq_fintype_card]; decide⟩

theorem signedRoots_val {c : ℂ} (hc : c ≠ 0) (ε : ℤˣ) :
    (signedRoots hc ε).val = (ε.val : ℂ) * c ^ (2⁻¹ : ℂ) := rfl

namespace BraidingParameter

variable [IsParameterPair χ τ]

theorem square_ne_zero (q : Refinements χ) : Lens.square χ τ q ≠ 0 := by
  intro e
  have h := Lens.square_unit χ τ q
  simp [e] at h

/-- Each refinement and each sign gives exactly one exchange. -/
def signed (h : ∀ a : A, a + a = 0) :
    Refinements χ × ℤˣ ≃ BraidingParameter χ τ :=
  (Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight (fun q : Refinements χ => signedRoots (square_ne_zero (τ:=τ) q))).trans
      ⟨fun x => ⟨h,x.1,x.2.val,x.2.property⟩,fun p => ⟨p.q,p.α,p.square⟩,
        fun _ => rfl,fun _ => rfl⟩)

theorem signed_α (h : ∀ a : A, a + a = 0) (q : Refinements χ) (ε : ℤˣ) :
    (signed (τ:=τ) h (q,ε)).α = (ε.val : ℂ) * Lens.square χ τ q ^ (2⁻¹ : ℂ) := rfl

/-- Choosing one refinement permits labeling all exchanges by a group
element and a root sign. -/
def byShift (h : ∀ a : A, a + a = 0) (q : Refinements χ) :
    A × ℤˣ ≃ BraidingParameter χ τ :=
  (Equiv.prodCongr (parameters χ q) (Equiv.refl _)).trans (signed h)

/-- The exchange parameters exist precisely for groups killed by two. -/
theorem nonempty_iff :
    Nonempty (BraidingParameter χ τ) ↔ ∀ a : A, a + a = 0 := by
  refine ⟨fun ⟨p⟩ => p.exponent, fun h => ?_⟩
  obtain ⟨q,hq⟩ := exists_refinement χ
  exact ⟨signed h (⟨q,hq⟩,1)⟩

theorem card (h : ∀ a : A, a + a = 0) :
    Nat.card (BraidingParameter χ τ) = Fintype.card A * 2 := by
  obtain ⟨q,hq⟩ := exists_refinement χ
  rw [Nat.card_congr (byShift (χ:=χ) (τ:=τ) h ⟨q,hq⟩).symm,Nat.card_prod,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,show Fintype.card ℤˣ = 2 by decide]

variable (p : BraidingParameter χ τ)

theorem α_ne_zero : p.α ≠ 0 := by
  intro e
  exact square_ne_zero p.q (p.square.symm.trans (by simp [e]))

include p in
theorem pairing_sq (a b : A) : χ a b * χ a b = 1 := by
  rw [← map_add_left (χ := χ),p.exponent,map_zero_left (χ := χ)]

include p in
theorem pairing_inv (a b : A) : (χ a b)⁻¹ = χ a b :=
  inv_eq_of_mul_eq_one_right (p.pairing_sq a b)

theorem diagonal (a : A) : p.q.val a ^ 2 = χ a a := by
  have h := p.q.property a a
  rw [p.exponent,p.q.property.zero] at h
  rw [pow_two,← p.pairing_inv a a]
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The inverse refinement has the same bicharacter. -/
def inverseRefinement : Refinements χ :=
  ⟨fun a => (p.q.val a)⁻¹,by
    intro a b
    dsimp only
    rw [p.q.property a b,mul_inv,p.pairing_inv,mul_inv]⟩

theorem inverse_square : Lens.square χ τ p.inverseRefinement = (Lens.square χ τ p.q)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  have u : (∑ a, (p.inverseRefinement.val a : ℂ)) = conj (gauss p.q.val 1) := by
    simp only [inverseRefinement,gauss,pow_one,map_sum,Units.val_inv_eq_inv_val,
      Complex.inv_eq_conj (p.q.property.norm _)]
  have v : (∑ a, (p.q.val a : ℂ)) = gauss p.q.val 1 := by simp [gauss]
  rw [Lens.square,Lens.square,u,v,mul_mul_mul_comm,← pow_two,Complex.mul_conj',
    p.q.property.norm_gauss (by decide : Odd 1),torsion_one,Nat.cast_one,mul_one,mul_comm]
  exact IsParameterPair.card_mul_sq (χ := χ)

/-- The parameters of the reverse braiding. -/
def reverse : BraidingParameter χ τ where
  exponent := p.exponent
  q := p.inverseRefinement
  α := p.α⁻¹
  square := by rw [inv_pow,p.square,p.inverse_square]

end BraidingParameter
end CatLib.TambaraYamagami
