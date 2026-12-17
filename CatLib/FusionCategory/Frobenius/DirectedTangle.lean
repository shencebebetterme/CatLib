/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:46:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignMoves

/-! # Every closed typed tangle admits an orientation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory Contraction FusionCenter
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

abbrev Choices (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :=
  ∀ A B : Shape C, (A.eval ⟶ B.eval) → Orient A → Orient B → Prop

variable (p : PivotalStructure C) (S : Choices C)

inductive Directed :
    (A B : Shape C) → (A.eval ⟶ B.eval) → Orient A → Orient B → Prop where
  | change {A B f x y} : S A B f x y → Directed A B f x y
  | move {A B e x y} : SignedMove A B e x y → Directed A B e.hom x y
  | cup (A : Shape C) (x : Orient A) :
      Directed .one (.prod A A.dual) (η_ A.eval ((A.eval)ᘁ)) () (x,(signs A).flip x)
  | cap (A : Shape C) (x : Orient A) :
      Directed (.prod A.dual A) .one (ε_ A.eval ((A.eval)ᘁ)) (x,(signs A).flip x) ()
  | turn (A : Shape C) (x : Orient A) :
      Directed .one (.prod A.dual A) (bidualCup (p.iso.app A.eval)) () (x,(signs A).flip x)
  | close (A : Shape C) (x : Orient A) :
      Directed (.prod A A.dual) .one (pivotalCap p A.eval) (x,(signs A).flip x) ()
  | comp {A B D f g x y z} : Directed A B f x y → Directed B D g y z →
      Directed A D (f ≫ g) x z
  | tensor {A B D E f g x y z t} : Directed A B f x y → Directed D E g z t →
      Directed (.prod A D) (.prod B E) (f ⊗ₘ g) (x,z) (y,t)

variable {p S} {R : ExtraArrows C}

def Admits (R : ExtraArrows C) (S : Choices C) : Prop :=
  ∀ {A B f}, R A B f → Signs.Witness (signs A) (signs B) (S A B f)

theorem orient {A B f} (h : Admits R S) (ht : Tangle p R A B f) :
    Signs.Witness (signs A) (signs B) (Directed p S A B f) := by
  induction ht with
  | change hu => exact (h hu).mono fun _ _ e => .change e
  | move he => exact (sign_move he).mono fun _ _ e => .move e
  | cup A =>
    apply (Signs.Witness.cup (signs A)).mono
    rintro ⟨⟩ ⟨x,y⟩ (e : (signs A).flip x = y)
    subst y
    exact .cup A x
  | cap A =>
    apply (Signs.Witness.cap (signs A)).mono
    rintro ⟨x,y⟩ ⟨⟩ (e : (signs A).flip x = y)
    subst y
    exact .cap A x
  | turn A =>
    apply (Signs.Witness.cup (signs A)).mono
    rintro ⟨⟩ ⟨x,y⟩ (e : (signs A).flip x = y)
    subst y
    exact .turn A x
  | close A =>
    apply (Signs.Witness.cap (signs A)).mono
    rintro ⟨x,y⟩ ⟨⟩ (e : (signs A).flip x = y)
    subst y
    exact .close A x
  | comp _ _ a b =>
    apply (a.comp b).mono
    rintro _ _ ⟨_,h₁,h₂⟩
    exact h₁.comp h₂
  | tensor _ _ a b =>
    exact (a.tensor b).mono fun _ _ e => e.1.tensor e.2

theorem orient_closed {f} (h : Admits R S) (ht : Tangle p R .one .one f) :
    Directed p S .one .one f () () := Signs.Witness.closed (orient h ht)

end CatLib.Frobenius.Alexander
