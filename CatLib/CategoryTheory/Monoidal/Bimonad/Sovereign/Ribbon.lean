/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:00:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Convolution

/-! # The Drinfeld criterion for self-duality -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

variable (R : RMatrix T)

omit [MonoidalCategory C] [IsBimonad T] [RigidCategory C] in
private theorem solve {a b c : Element T} (e : Central a) (h : star c (star b a) = T.η) :
    star a (star (star c b) c) = c := by
  rw [← star_assoc,star_central _ _ e,star_assoc c b a,h,star_left]

/-- Theorem 8.14, second assertion. The inverse of the pivot is its antipode. -/
theorem ribbon (v : R.Twist) :
    let g := (twists l r p R v).val
    let u := drinfeld l r p R
    v.SelfDual l ↔ antipode l r u =
      star (star (antipode l r g) u) (antipode l r g) := by
  let g := (twists l r p R v).val
  let u := drinfeld l r p R
  have h : star (antipode l r g) (star u v.θ) = T.η := by
    rw [← show g = star u v.θ from twists_val _ _ _ _ _,← star_inverse]
    exact (inverse l r g (twists l r p R v).property.1).1
  have t : star (antipode l r v.θ) (antipode l r u) = antipode l r g := by
    rw [← anti,← show g = star u v.θ from twists_val _ _ _ _ _]
  rw [selfDual l r R,← cancel_star (antipode l r u) _ _
    (anti_invertible l r u (drinfeld_invertible l r p R)),t]
  change _ ↔ antipode l r u = star (star (antipode l r g) u) (antipode l r g)
  conv_rhs => rw [← star_cancel v.θ _ _ v.invertible,solve v.central h,eq_comm]

omit [MonoidalCategory C] [IsBimonad T] [RigidCategory C] in
private theorem sandwich {a b c : Element T}
    (h : star a (star b a) = T.η) (e : Inverse a c) (t : Inverse c a) : star c c = b := by
  rw [star_inverse] at e t
  calc
    _ = star c (star (star a (star b a)) c) := by rw [h,star_left]
    _ = b := by rw [← star_assoc,← star_assoc,e,star_left,star_assoc,t,star_right]

/-- Corollary 8.15, for any chosen convolution inverse. -/
theorem ribbon_square (v : R.Twist) (h : v.SelfDual l) (w : Element T)
    (s : Inverse v.θ w) (t : Inverse w v.θ) :
    let u := drinfeld l r p R
    star w w = star u (antipode l r u) ∧ star w w = star (antipode l r u) u := by
  obtain ⟨e,f⟩ := inverse l r _ (twists l r p R v).property.1
  rw [star_inverse,twists_val,anti,(selfDual l r R v).mp h] at e f
  constructor
  · apply sandwich _ s t
    rw [star_central v.θ _ v.central] at f
    rw [← star_central v.θ (drinfeld l r p R) v.central] at f
    rw [← star_assoc] at f
    rw [← star_assoc,← star_assoc]
    exact f
  · apply sandwich _ s t
    rw [star_assoc,← star_assoc _ _ v.θ] at e
    exact e

/-- Corollary 8.16. -/
theorem involutory_twist (h : square l r p = 𝟙 T) :
    ∃ v : R.Twist, Inverse (drinfeld l r p R) v.θ ∧ Inverse v.θ (drinfeld l r p R) ∧
      (v.SelfDual l ↔ antipode l r (drinfeld l r p R) = drinfeld l r p R) := by
  have t : Grouplike (T.η : Element T) := by
    rw [grouplike_iff,sharp_eta]
    exact ⟨fun _ _ => (id_tensorHom_id _ _).symm,rfl⟩
  let g : Pivot l r p := ⟨_,t,(involutory_iff l r p).mp h⟩
  let v := (twists l r p R).symm g
  have e : (twists l r p R v).val = T.η :=
    congrArg Subtype.val ((twists l r p R).apply_symm_apply g)
  have w := (twists_val l r p R v).symm.trans e
  refine ⟨v,?_,?_,?_⟩
  · rw [star_inverse,star_central _ _ v.central,w]
  · exact (star_inverse _ _).mpr w
  · simpa only [e,anti_unit,star_left,star_right] using ribbon l r p R v

end CatLib.Bimonad.Sovereign
