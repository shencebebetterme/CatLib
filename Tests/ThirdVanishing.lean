/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:54:11 +08:00
-/
import CatLib.FusionCategory.Rigidity.ThirdVanishing

/-! # Degree-three Ocneanu rigidity for arbitrary characteristic-zero fusion categories -/

open CategoryTheory CatLib CatLib.DavydovYetter

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]

example (c : AssociatorCochain C) (hc : d₃ C k c = 0) :
    ∃ b : TwoCochain (𝟭 C), d₂ (𝟭 C) k b = c :=
  ⟨_, AssociatorCochain.d₂_neg_averageLast k c hc⟩

example (z : ThreeCocycles C k) :
    d₂ (𝟭 C) k (threeCocyclePrimitive k z) = z.val := d₂_threeCocyclePrimitive k z

example : Subsingleton (H3 C k) := subsingleton_H3 k C

example (c : ThreeCocycles C k) : classOf₃ C k c = 0 := by
  let := subsingleton_H3 k C
  exact Subsingleton.elim _ _

include k in
example (x y : AssociatorDeformation C) : ∃ t, x.Intertwines y t :=
  AssociatorDeformation.rigidity k x y

include k in
example (x : FormalAssociator C) :
    Nonempty (FormalAssociator.Gauge x (FormalAssociator.trivial C)) :=
  FormalAssociator.rigidity k x

#print axioms AssociatorCochain.closed_faces
#print axioms AssociatorCochain.exists_two_average
#print axioms AssociatorCochain.average_closed_faces
#print axioms AssociatorCochain.d₂_neg_averageLast
#print axioms d₂_threeCocyclePrimitive
#print axioms range_d₂_eq_ker_d₃
#print axioms subsingleton_H3
#print axioms AssociatorDeformation.rigidity
#print axioms FormalAssociator.rigidity
