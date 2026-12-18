/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:53:38 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Words
public import CatLib.Models.GradedVec.Twist.CentralUnit

/-! # Homogeneous vectors and the local crossing formula -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open CategoryTheory MonoidalCategory BraidedCategory GradedVec TwistedGradedVec ArtinBraid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {X Y Z : Center (TwistedGradedVec ω h)}
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "C" => Center (TwistedGradedVec ω h)

abbrev underlying (X : Center (TwistedGradedVec ω h)) :=
  ObjectProperty.FullSubcategory.obj (Sigma.fst X)
abbrev Fiber (X : Center (TwistedGradedVec ω h)) (a : G) : Type u := (underlying X).obj ⟨a⟩
abbrev Vec (X : Center (TwistedGradedVec ω h)) := Σ a, Fiber X a

def shift (t : kˣ) (x : Vec X) : Vec X := ⟨x.1,(t : k) • x.2⟩
def send (f : X ⟶ Y) (x : Vec X) : Vec Y := ⟨x.1, f.f.hom.app ⟨x.1⟩ x.2⟩
def joinVec (x : Vec X) (y : Vec Y) : Vec (X ⊗ Y) :=
  ⟨x.1*y.1,pureTensor (underlying X) (underlying Y) rfl x.2 y.2⟩

@[simp] theorem send_id (x : Vec X) : send (𝟙 X) x = x := rfl
theorem send_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Vec X) :
    send (f ≫ g) x = send g (send f x) := rfl
theorem inj_send (e : X ≅ Y) : Function.Injective (send e.hom) := by
  intro x y hxy
  simpa only [← send_comp,e.hom_inv_id,send_id] using congrArg (send e.inv) hxy

@[simp] theorem shift_one (x : Vec X) : shift 1 x = x := by simp [shift]
theorem shift_mul (a b : kˣ) (x : Vec X) : shift a (shift b x) = shift (a*b) x := by
  simp [shift,mul_smul]
theorem send_shift (f : X ⟶ Y) (a : kˣ) (x : Vec X) :
    send f (shift a x) = shift a (send f x) := by simp [send,shift]
theorem join_shift_left (a : kˣ) (x : Vec X) (y : Vec Y) :
    joinVec (shift a x) y = shift a (joinVec x y) := by
  unfold joinVec shift
  dsimp only
  rw [pureTensor_smul_left]
theorem join_shift_right (a : kˣ) (x : Vec X) (y : Vec Y) :
    joinVec x (shift a y) = shift a (joinVec x y) := by
  unfold joinVec shift
  dsimp only
  rw [pureTensor_smul_right]

theorem send_left (x : Vec X) (y : Vec Y) (f : Y ⟶ Z) :
    send (X ◁ f) (joinVec x y) = joinVec x (send f y) := by
  exact congrArg (Sigma.mk (β := Fiber (X ⊗ Z)) (x.1*y.1))
    (whiskerLeft_pureTensor (underlying X) (underlying Y) rfl f.f.hom x.2 y.2)
theorem send_right (x : Vec X) (y : Vec Y) (f : X ⟶ Z) :
    send (f ▷ Y) (joinVec x y) = joinVec (send f x) y := by
  exact congrArg (Sigma.mk (β := Fiber (Z ⊗ Y)) (x.1*y.1))
    (whiskerRight_pureTensor (underlying X) (underlying Y) rfl f.f.hom x.2 y.2)

theorem join_eq (x : Vec X) (y : Vec Y) {g : G} (p : x.1*y.1 = g) :
    (⟨g,pureTensor (underlying X) (underlying Y) p x.2 y.2⟩ : Vec (X ⊗ Y)) = joinVec x y := by
  subst g; rfl

theorem send_assoc (x : Vec X) (y : Vec Y) (z : Vec Z) :
    send (α_ X Y Z).hom (joinVec (joinVec x y) z) =
      shift (ω x.1 y.1 z.1) (joinVec x (joinVec y z)) := by
  rw [← join_eq x (joinVec y z) (show x.1*(y.1*z.1) = x.1*y.1*z.1 from (mul_assoc ..).symm)]
  exact congrArg (Sigma.mk (β := Fiber (X ⊗ Y ⊗ Z)) (x.1*y.1*z.1))
    (twistAssociator_hom_pureTensor ω (underlying X) (underlying Y) (underlying Z)
      rfl rfl x.2 y.2 z.2)

abbrev Label (X : Center (TwistedGradedVec ω h)) := ∀ a, Fiber X a

def strand (x : Label X) (a : G × G) : Vec X :=
  ⟨degree a,centralTransport X a.2 (ConjugationAction.target_eq a.1 a.2) (x a.1)⟩

theorem send_braid (x : Label X) (a : G × G) (y : Vec X) :
    send (β_ X X).hom (joinVec (strand x a) y) =
      shift (doubleTheta ω a.1 a.2 y.1) (joinVec y (strand x (advance a y.1))) := by
  have p : degree a * y.1 = y.1 * degree (advance a y.1) := by
    simp [degree,advance,rightConjugation,mul_assoc]
  rw [← join_eq y (strand x (advance a y.1)) p.symm]
  have e := centralTransport_pure X X.1 p rfl (strand x a).2 y.2
  dsimp only [strand] at e
  erw [centralTransport_comp X _ _ (ConjugationAction.target_eq a.1 a.2) p (x a.1) (ConjugationAction.target_eq a.1 (a.2*y.1)),
    pureTensor_smul_right] at e
  exact congrArg (Sigma.mk (β := Fiber (X ⊗ X)) (degree a * y.1)) e

def factor (ω : G → G → G → kˣ) (g : G) (a : G × G) (b : G) :=
  ω g (degree a) b * doubleTheta ω a.1 a.2 b / ω g b (degree (advance a b))

theorem send_last (x : Label X) (a : G × G) (y : Vec X) (z : Vec Z) :
    send (lastCrossing X Z).hom (joinVec (joinVec z (strand x a)) y) =
      shift (factor ω z.1 a y.1) (joinVec (joinVec z y) (strand x (advance a y.1))) := by
  apply inj_send (α_ Z X X)
  rw [← send_comp,lastCrossing,Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,whiskerLeftIso_hom,
    send_comp,send_assoc,send_shift,send_left,send_braid,join_shift_right,shift_mul,
    send_shift,send_assoc,shift_mul,factor]
  dsimp only [strand]
  rw [div_mul_cancel]

end CatLib.TwistedBraid
