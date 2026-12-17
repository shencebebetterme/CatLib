/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:45:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignRules
public import CatLib.FusionCategory.Frobenius.Tangle

/-! # Orienting all the strands of a boundary reordering -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory Contraction FusionCenter
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

@[reducible] def signs : Shape C → Signs
  | .one => .empty
  | .strand _ => .bit
  | .prod A B => (signs A).pair (signs B)
  | .dual A => signs A

abbrev Orient (A : Shape C) := (signs A).ι

inductive SignedMove :
    (A B : Shape C) → (A.eval ≅ B.eval) → Orient A → Orient B → Prop where
  | refl (A x) : SignedMove A A (Iso.refl _) x x
  | symm {A B e x y} : SignedMove A B e x y → SignedMove B A e.symm y x
  | trans {A B D e f x y z} : SignedMove A B e x y → SignedMove B D f y z →
      SignedMove A D (e ≪≫ f) x z
  | tensor {A B D E e f x y z t} : SignedMove A B e x y → SignedMove D E f z t →
      SignedMove (.prod A D) (.prod B E) (e ⊗ᵢ f) (x,z) (y,t)
  | assoc (A B D : Shape C) (x : Orient A) (y : Orient B) (z : Orient D) :
      SignedMove (.prod (.prod A B) D) (.prod A (.prod B D))
        (α_ A.eval B.eval D.eval) ((x,y),z) (x,y,z)
  | left (A x) : SignedMove (.prod .one A) A (λ_ A.eval) ((),x) x
  | right (A x) : SignedMove (.prod A .one) A (ρ_ A.eval) (x,()) x
  | braid (A B x y) :
      SignedMove (.prod A B) (.prod B A) (β_ A.eval B.eval) (x,y) (y,x)

variable {A B : Shape C} {e : A.eval ≅ B.eval}

theorem route (h : Bundle.Reorder A B e) :
    ∃ p : Orient A ≃ Orient B, p (signs A).zero = (signs B).zero ∧
      (∀ x y, (signs B).H (p x) (p y) = (signs A).H x y) ∧
      ∀ x, SignedMove A B e x (p x) := by
  induction h with
  | refl A => exact ⟨Equiv.refl _,rfl,fun _ _ => rfl,.refl A⟩
  | symm _ ih =>
    obtain ⟨p,hp,he,hs⟩ := ih
    refine ⟨p.symm,p.symm_apply_eq.mpr hp.symm,?_,?_⟩
    · intro x y
      simpa only [Equiv.apply_symm_apply] using (he (p.symm x) (p.symm y)).symm
    · intro x
      simpa only [Equiv.apply_symm_apply] using (hs (p.symm x)).symm
  | trans _ _ a b =>
    obtain ⟨p,hp,he,hs⟩ := a
    obtain ⟨q,hq,hf,ht⟩ := b
    exact ⟨p.trans q,(congrArg q hp).trans hq,fun x y => (hf _ _).trans (he x y),
      fun x => (hs x).trans (ht _)⟩
  | tensor _ _ a b =>
    obtain ⟨p,hp,he,hs⟩ := a
    obtain ⟨q,hq,hf,ht⟩ := b
    exact ⟨p.prodCongr q,Prod.ext hp hq,fun x y => congrArg₂ (· * ·) (he x.1 y.1) (hf x.2 y.2),
      fun x => (hs x.1).tensor (ht x.2)⟩
  | assoc A B D =>
    exact ⟨Equiv.prodAssoc _ _ _,rfl,fun x y => (mul_assoc _ _ _).symm,
      fun x => .assoc A B D x.1.1 x.1.2 x.2⟩
  | left A =>
    exact ⟨Equiv.punitProd _,rfl,fun x y => (one_mul _).symm,fun x => .left A x.2⟩
  | right A =>
    exact ⟨Equiv.prodPUnit _,rfl,fun x y => (mul_one _).symm,fun x => .right A x.1⟩
  | braid A B =>
    exact ⟨Equiv.prodComm _ _,rfl,fun x y => mul_comm _ _,fun x => .braid A B x.1 x.2⟩

theorem sign_move (h : Bundle.Reorder A B e) :
    Signs.Witness (signs A) (signs B) (SignedMove A B e) := by
  obtain ⟨p,hp,he,hs⟩ := route h
  exact (Signs.Witness.permute _ _ p hp he).mono fun x _ h => h ▸ hs x

end CatLib.Frobenius.Alexander
