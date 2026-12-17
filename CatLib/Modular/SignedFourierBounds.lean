/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:40:08 +08:00
-/
module

public import CatLib.Modular.InverseDiagonal

/-! # Fourier bounds for two rows and columns related by a sign

The twist-fixed Fourier vector and the difference of its two translates
give the two inequalities of Dong–Palcoux–Plessis, Lemma 3.6. Only the
indicated entries and twist periods are used.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private def ordinaryColumns (O I : Type*) : (O ⊕ I) ⊕ O ↪ Bool × (O ⊕ I) where
  toFun
    | .inl i => (false,i)
    | .inr o => (true,.inl o)
  inj' := by rintro (i|i) (j|j) eq <;> simp_all

private def signedColumns (O I : Type*) : Bool × I ↪ Bool × (O ⊕ I) where
  toFun x := (x.1,.inr x.2)
  inj' := by rintro ⟨i,x⟩ ⟨j,y⟩ eq; simpa using eq

/-- In the normalization of the actual matrix entries, the sum of the signed
Fourier masses plus twice the ordinary masses is at most `d/c`. The second
vector bounds four times the signed mass by `d gcd(c,4)/c`. -/
theorem CongruenceMatrices.signed_fourier_bounds {N : ℕ} [NeZero N]
    {L G O I : Type*} [Fintype L] [Fintype G] [Fintype O] [Fintype I]
    {θ : L → ℂ} {S : L → L → ℂ} (M : CongruenceMatrices (N := N) θ S)
    (B : Bool × G ↪ L) (A : Bool × (O ⊕ I) ↪ L)
    (rowPeriod : ∀ g, θ (B (false,g))=1 ∧ θ (B (true,g))^2=1)
    (columnPeriod : ∀ i, θ (A (false,i))=1)
    (ordinaryPeriod : ∀ o, θ (A (true,.inl o))=1)
    (signedPeriod : ∀ i, θ (A (true,.inr i))^2=1)
    (f : G → O ⊕ I → ℂ)
    (block : ∀ g i, S (B (false,g)) (A (false,i))=f g i ∧ S (B (false,g)) (A (true,i))= -f g i)
    (signed : ∀ g i, S (B (true,g)) (A (false,.inr i))= -f g (.inr i) ∧
      S (B (true,g)) (A (true,.inr i))=f g (.inr i))
    (ξ : DirichletCharacter ℂ N) (η : G → ℂ) (unit : ∀ g, ‖η g‖=1)
    (move : ∀ u : (ZMod N)ˣ, ∃ π : Equiv.Perm G, (∀ g, η g=ξ u*η (π g)) ∧
      ∀ b g, M.action (diagonal u⁻¹) (basisVector (B (b,g)))=basisVector (B (b,π g))) :
    let z i := ∑ g, η g*f g i
    let Fplus := ∑ o : O, ‖z (.inl o)‖^2
    let Fminus := ∑ i : I, ‖z (.inr i)‖^2
    Fminus+2*Fplus ≤ Fintype.card G / (ξ.conductor:ℝ) ∧
      4*Fminus ≤ Fintype.card G * ((ξ.conductor.gcd 4:ℝ)/ξ.conductor) := by
  classical
  intro z plus minus
  let B0 : G ↪ L := ⟨fun g => B (false,g),fun _ _ e => (Prod.mk.inj (B.inj' e)).2⟩
  have one := conductor_bound_coordinates_inverse_diagonal M ξ 1 B0 ((ordinaryColumns O I).trans A) η unit
    (fun g => by change θ (B (false,g))^1=1; rw [pow_one,(rowPeriod g).1])
    (fun j => by cases j with
      | inl i => change θ (A (false,i))^1=1; rw [pow_one,columnPeriod]
      | inr o => change θ (A (true,.inl o))^1=1; rw [pow_one,ordinaryPeriod])
    (fun u => by obtain ⟨π,hπ,h⟩ := move u; exact ⟨π,h false,hπ⟩)
  let a (x : Bool × G) := if x.1 then -η x.2 else η x.2
  have two := conductor_bound_coordinates_inverse_diagonal M ξ 2 B ((signedColumns O I).trans A) a
    (by rintro ⟨b,g⟩; cases b <;> simp [a,unit])
    (by
      rintro ⟨b,g⟩
      cases b
      · rw [(rowPeriod g).1,one_pow]
      · exact (rowPeriod g).2)
    (by
      rintro ⟨b,i⟩
      cases b
      · exact by change θ (A (false,.inr i))^2=1; rw [columnPeriod,one_pow]
      · exact signedPeriod i)
    (fun u => by
      obtain ⟨π,hπ,h⟩ := move u
      refine ⟨Equiv.prodCongr (Equiv.refl _) π,?_,?_⟩
      · rintro ⟨b,g⟩; exact h b g
      · rintro ⟨b,g⟩; cases b <;> simp [a,hπ g])
  have plus0 (i : O ⊕ I) : (∑ g, η g*S (B0 g) (A (false,i)))=z i :=
    Finset.sum_congr rfl fun g _ => congrArg (η g * ·) (block g i).1
  have plus1 (i : O ⊕ I) : (∑ g, η g*S (B0 g) (A (true,i)))= -z i := by
    change _ = -(∑ g,η g * f g i)
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ => (congrArg (η g * ·) (block g i).2).trans (mul_neg ..)
  have even (b : Bool) (i : I) : (∑ x, a x * S (B x) (A (b,.inr i))) =
      if b then -(2*z (.inr i)) else 2*z (.inr i) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rw [show (2:ℂ)*z (.inr i) = ∑ g, 2*(η g*f g (.inr i)) from Finset.mul_sum ..]
      apply Finset.sum_congr rfl
      intro g _
      change -η g*S (B (true,g)) (A (false,.inr i))+η g*S (B (false,g)) (A (false,.inr i))=_
      rw [(signed g i).1,(block g (.inr i)).1]; ring
    · rw [show (2:ℂ)*z (.inr i) = ∑ g, 2*(η g*f g (.inr i)) from Finset.mul_sum ..,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro g _
      change -η g*S (B (true,g)) (A (true,.inr i))+η g*S (B (false,g)) (A (true,.inr i))=_
      rw [(signed g i).2,(block g (.inr i)).2]; ring
  change (∑ j : (O ⊕ I) ⊕ O, ‖∑ g, η g * S (B0 g) (A (ordinaryColumns O I j))‖^2) ≤ _ at one
  simp only [Fintype.sum_sum_type,ordinaryColumns,Function.Embedding.coeFn_mk,plus0,plus1,norm_neg,
    one_pow,Nat.gcd_one_right,Nat.cast_one] at one
  change (∑ j : Bool × I, ‖∑ x, a x * S (B x) (A (j.1,.inr j.2))‖^2) ≤ _ at two
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,even,Bool.false_eq_true,↓reduceIte,norm_neg,
    norm_mul,mul_pow,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at two
  norm_num only [RCLike.norm_ofNat] at two
  simp only [←Finset.mul_sum] at two
  dsimp only [minus,plus]
  constructor
  · rw [div_eq_mul_inv] at one ⊢; linarith only [one]
  · linarith only [two]

end CatLib.CongruenceProjection
