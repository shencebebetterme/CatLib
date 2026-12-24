/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:20:48 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CochainSequence
public import CatLib.CategoryTheory.Homological.Bar.ExtendAssociative

/-! # The coboundary of a lifted cochain

Lifting through the complementary projection gives a concrete
snake-lemma chase. The coboundary of this lift is minus the pullback
of the unsigned product with the one-cocycle of the extension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z : C} {i : X ⟶ Y} {q : Y ⟶ Z}

namespace AllowableExact
open Bar
variable {L : D ⥤ C} (a : L ⊣ U)
  (h : AllowableExact U i q)

local notation "G" => Adjunction.toComonad a
local notation "ε" => Adjunction.counit a
local notation "P" => Bar.power (Comonad.toFunctor (Adjunction.toComonad a))
local notation "T" => Bar.term (Comonad.toFunctor (Adjunction.toComonad a))
local notation "∂" => Bar.d (Adjunction.counit a)
local notation "R" => Bar.augmented (Adjunction.counit a)

variable [Preadditive D] [U.Additive]

attribute [local instance] powerAdditive
attribute [local instance] additive

variable (k : Type*) [CommRing k] [Linear k C] (N : C) (n : ℕ)
local notation "H" => fun M j => HomologicalComplex.homology (Bar.complex (ε) M k N) j
local notation "p₁" => precomp (Adjunction.counit a) k N q
local notation "p₂" => precomp (Adjunction.counit a) k N i

/-- Lift a cochain on the kernel to the middle object. -/
def liftCochain (f : T (n+1) X ⟶ N) : T (n+1) Y ⟶ N :=
  extendAt (G) n 0 (h.retractMap a) ≫ f

theorem restrict_lift (f : T (n+1) X ⟶ N) :
    ((P) (n+1)).map i ≫ h.liftCochain a N n f = f := by
  erw [liftCochain, extendAt_zero, map_succ, ← assoc, ← CategoryTheory.Functor.map_comp,
    coextend_retract, CategoryTheory.Functor.map_id, id_comp]

/-- The two signs in the FGS connecting map cancel, leaving this
unsigned composition on representatives. -/
def connectCochain (f : T (n+1) X ⟶ N) : T (n+2) Z ⟶ N :=
  extendAt (G) n 1 (X := Z) (h.extensionMap a) ≫ f

theorem connect_closed (f : T (n+1) X ⟶ N) (hf : ∂ (n+1) X ≫ f = 0) :
    ∂ (n+2) Z ≫ h.connectCochain a N n f = 0 := by
  erw [connectCochain, ← assoc, extendAt_d (G) n 1 (X := Z) (h.extensionMap a),
    extensionMap_closed, extendAt_zero_map, zero_add, Preadditive.zsmul_comp,
    assoc, assoc, hf, comp_zero, comp_zero, smul_zero]

theorem coboundary_lift (f : T (n+1) X ⟶ N) (hf : ∂ (n+1) X ≫ f = 0) :
    ∂ (n+1) Y ≫ h.liftCochain a N n f =
      ((P) (n+2)).map q ≫ (-h.connectCochain a N n f) := by
  erw [liftCochain, ← assoc, extendAt_d_zero (G) n (h.retractMap a),
    Preadditive.add_comp, assoc, hf, comp_zero, add_zero, d_retractMap]
  have e : -( ((P) 2).map q ≫ h.extensionMap a) =
      (-1 : ℤ) • (((P) 2).map q ≫ h.extensionMap a) := (neg_one_smul ℤ _).symm
  erw [e, extendAt_zsmul, neg_one_smul, ← extendAt_map, Preadditive.neg_comp,
    assoc, connectCochain, Preadditive.comp_neg]

variable {N n}

def connectCycle (f : (R X).cocycles k N n) : (R Z).cocycles k N (n+1) :=
  ⟨h.connectCochain a N n f.val, h.connect_closed a N n f.val f.property⟩

end AllowableExact

end CatLib
