/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:37:21 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.ComposeBicone
public import CatLib.Models.VerlindeTwo.TensorAgreement

/-! # The two complete fusion-tree decompositions

Tensor the binary decomposition by the remaining module, then substitute
the binary decomposition of each resulting pair. The two resulting
biproducts have exactly the inclusion and projection maps used to compute
the F-coefficients in the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c : Weight)

local notation "P" => project hq
local notation "H" => quotientTensor hq
local notation "L" => Functor.obj (Functor.flip H) (Functor.obj P (alcove hq c))
local notation "R" => Functor.obj H (Functor.obj P (alcove hq a))

abbrev LeftPath := Σ u : {u // channel a b u}, {d // channel u.val c d}
abbrev RightPath := Σ v : {v // channel b c v}, {d // channel a v.val d}

def leftTree : Bicone (fun x : LeftPath a b c => (P).obj (alcove hq x.2.val)) :=
  composeBicone ((L).mapBicone (channelBicone hq a b))
    (fun (u : {u // channel a b u}) => channelBicone hq u.val c)
    ((P).mapIso (tensorLeftIso hq a b c)) (fun (u : {u // channel a b u}) => (P).mapIso (tensorPairIso hq u.val c))

def rightTree : Bicone (fun x : RightPath a b c => (P).obj (alcove hq x.2.val)) :=
  composeBicone ((R).mapBicone (channelBicone hq b c))
    (fun (v : {v // channel b c v}) => channelBicone hq a v.val)
    ((P).mapIso (tensorRightIso hq a b c)) (fun (v : {v // channel b c v}) => (P).mapIso (tensorPairIso hq a v.val))

def leftTreeIsBilimit : (leftTree hq a b c).IsBilimit :=
  composeIsBilimit _ _ _ _ (isBilimitOfPreserves (L) (channelIsBilimit hq a b))
    (fun (u : {u // channel a b u}) => channelIsBilimit hq u.val c)

def rightTreeIsBilimit : (rightTree hq a b c).IsBilimit :=
  composeIsBilimit _ _ _ _ (isBilimitOfPreserves (R) (channelIsBilimit hq b c))
    (fun (v : {v // channel b c v}) => channelIsBilimit hq a v.val)

theorem leftTree_ι (x : LeftPath a b c) :
    (leftTree hq a b c).ι x =
      channelInc hq x.1.val c x.2.val ≫ appendInc hq a b c x.1.val := by
  rw [appendInc_eq]
  rfl

theorem rightTree_π (x : RightPath a b c) :
    (rightTree hq a b c).π x =
      prependProj hq a b c x.1.val ≫ channelProj hq a x.1.val x.2.val := by
  rw [prependProj_eq,Category.assoc,Category.assoc]
  rfl

/-- Left paths are jointly epic in the trace quotient. -/
theorem left_jointly_epi {X : Quotient hq} (f g : (P).obj (leftTriple hq a b c) ⟶ X)
    (h : ∀ u d, channel a b u → channel u c d →
      channelInc hq u c d ≫ appendInc hq a b c u ≫ f =
        channelInc hq u c d ≫ appendInc hq a b c u ≫ g) : f = g := by
  apply (leftTreeIsBilimit hq a b c).isColimit.hom_ext
  rintro ⟨x⟩
  change (leftTree hq a b c).ι x ≫ f = (leftTree hq a b c).ι x ≫ g
  rw [leftTree_ι,Category.assoc,Category.assoc]
  exact h _ _ x.1.property x.2.property

/-- Right paths are jointly monic in the trace quotient. -/
theorem right_jointly_mono {X : Quotient hq} (f g : X ⟶ (P).obj (rightTriple hq a b c))
    (h : ∀ v d, channel b c v → channel a v d →
      f ≫ prependProj hq a b c v ≫ channelProj hq a v d =
        g ≫ prependProj hq a b c v ≫ channelProj hq a v d) : f = g := by
  apply (rightTreeIsBilimit hq a b c).isLimit.hom_ext
  rintro ⟨x⟩
  change f ≫ (rightTree hq a b c).π x = g ≫ (rightTree hq a b c).π x
  rw [rightTree_π]
  exact h _ _ x.1.property x.2.property

end CatLib.VerlindeTwo.Summand
