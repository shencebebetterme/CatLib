/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:33:23 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.PrimitiveDiagonal
public import CatLib.Algebra.Bicharacter.CyclicOrthogonal
public import Mathlib.Algebra.Group.Prod

/-! # Odd bicharacters are classified by their diagonal Gauss sums -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

def Isometric : Prop := ∃ e : A ≃+ B, ∀ a b, ψ (e a) (e b) = χ a b

variable [IsNondegenerateBicharacter χ] [IsNondegenerateBicharacter ψ]

theorem glue (x : A) (y : B) {n : ℕ} [NeZero n] (hx : n • x = 0) (hy : n • y = 0)
    (prim : orderOf (χ x x) = n) (same : ψ y y = χ x x)
    (u : Isometric (restrict χ (perp χ x)) (restrict ψ (perp ψ y))) :
    Isometric χ ψ := by
  obtain ⟨e,he⟩ := u
  have p : orderOf (ψ y y) = n := same ▸ prim
  let f := splitting χ x hx prim
  let g := splitting ψ y hy p
  let j := (AddEquiv.refl (ZMod n)).prodCongr e
  refine ⟨f.symm.trans (j.trans g),fun a b => ?_⟩
  obtain ⟨a,rfl⟩ := f.surjective a
  obtain ⟨b,rfl⟩ := f.surjective b
  change ψ (g (j (f.symm (f a)))) (g (j (f.symm (f b)))) = χ (f a) (f b)
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  unfold f g
  rw [pairing_split χ x hx prim,pairing_split ψ y hy p,same]
  exact congrArg (_ * ·) (he a.2 b.2)

variable [Fintype A] [Fintype B]

theorem complement_size (x : A) {n : ℕ} [NeZero n] (hx : n • x = 0)
    (prim : orderOf (χ x x) = n) :
    Fintype.card A = n * Fintype.card (perp χ x) := by
  rw [← Fintype.card_congr (splitting χ x hx prim).toEquiv,Fintype.card_prod,ZMod.card]

/-- Reconstruct by matching one primitive diagonal entry, taking its
orthogonal complement and cancelling its nonvanishing Gauss sums. -/
theorem odd_classification (odd : Odd (Fintype.card A))
    (h : ∀ j, moment χ j = moment ψ j) : Isometric χ ψ := by
  generalize hk : Fintype.card A = k
  induction k using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    have eq : Fintype.card A = Fintype.card B := by
      simpa [moment,gauss] using h 0
    by_cases big : 1 < Fintype.card A
    · have odd' : Odd (Fintype.card B) := eq ▸ odd
      obtain ⟨n,x,y,hn,hx,hy,p,same⟩ := matching_line χ ψ odd odd' big h
      have : NeZero n := ⟨by omega⟩
      have p' : orderOf (ψ y y) = n := same ▸ p
      have := perp_nondegenerate χ x hx p
      have := perp_nondegenerate ψ y hy p'
      have size := complement_size χ x hx p
      have lt : Fintype.card (perp χ x) < k := by
        rw [← hk,size]
        exact lt_mul_of_one_lt_left Fintype.card_pos hn
      refine glue χ ψ x y hx hy p same (ih _ lt _ _
        (Odd.of_dvd_nat odd (by rw [size]; exact Nat.dvd_mul_left _ _)) ?_ rfl)
      intro j
      have a := h j
      have b := moment_ne_zero χ odd j
      rw [moment_split χ x hx p] at a b
      rw [moment_split ψ y hy p',same] at a
      exact mul_left_cancel₀ (left_ne_zero_of_mul b) a
    · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp
        (mt Fintype.one_lt_card_iff_nontrivial.mpr big)
      have : Subsingleton B := not_nontrivial_iff_subsingleton.mp
        (mt Fintype.one_lt_card_iff_nontrivial.mpr (eq ▸ big))
      let e := AddEquiv.ofBijective (0 : A →+ B)
        ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
      refine ⟨e,fun a b => ?_⟩
      rw [Subsingleton.elim a 0,map_zero,IsSymmetricBicharacter.map_zero_left (χ := χ),
        IsSymmetricBicharacter.map_zero_left (χ := ψ)]

end CatLib.Bicharacter
