/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:21:25 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CoboundaryLift
public import CatLib.CategoryTheory.Homological.Bar.Associativity

/-! # The connecting map as a signed Yoneda product

With the bar differential starting at the coefficient, the
connecting map of FGS Theorem 2.9 is the negative of the snake
map on the contravariant Hom complexes.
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

theorem snake_classOf (f : (R X).cocycles k N n) :
    h.snake a k N n ((R X).classOf k N n f) =
      -((R Z).classOf k N (n+1) (h.connectCycle a k f)) := by
  rw [← map_neg]
  refine CochainOf.δ_classOf _ ((R Z).differential_sq k N) _
    ((R X).differential_sq k N) n (h.shortExact a k N) f (h.liftCochain a N n f.val)
    (h.restrict_lift a N n f.val) _ ?_
  rw [CochainOf.d_eq _ ((R Y).differential_sq k N)]
  exact (h.coboundary_lift a N n f.val f.property).symm

/-- FGS convention on connecting morphisms. -/
def connect : H X n →ₗ[k] H Z (n+1) := -h.snake a k N n

theorem connect_classOf (f : (R X).cocycles k N n) :
    h.connect a k N n ((R X).classOf k N n f) =
      (R Z).classOf k N (n+1) (h.connectCycle a k f) := by
  rw [connect, LinearMap.neg_apply, snake_classOf, neg_neg]

variable [U.Faithful] [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
local notation "res" => resolution a

/-- FGS Theorem 2.9, including the sign on the Yoneda product. -/
theorem connect_yoneda (x : H X n) :
    h.connect a k N n x = (-1 : ℤ)^n •
      Augmented.regrade k (R Z) N (Nat.one_add n)
        (Augmented.yoneda k (res Z) (res X) (h.extensionClass a k) x) := by
  obtain ⟨f, rfl⟩ := (R X).classOf_surjective k N n x
  let l := yonedaLift (G) 1 (X := Z) (h.extensionMap a) (h.extensionMap_closed a)
  have e : Augmented.regrade k (R Z) N (Nat.one_add n)
      ((R Z).classOf k N (1+n) (l.product k f)) =
        (R Z).classOf k N (n+1) ((-1 : ℤ)^n • h.connectCycle a k f) := by
    apply Augmented.regrade_class
    change liftMap (G) 1 (X := Z) (h.extensionMap a) n ≫ f.val =
      (R Z).castTerm (Nat.one_add n) ≫ ((-1 : ℤ)^n • h.connectCochain a N n f.val)
    erw [liftMap, Preadditive.zsmul_comp, mul_one, assoc, Preadditive.comp_zsmul]
    rfl
  erw [connect_classOf, extensionClass, Augmented.yoneda_classOf k (res Z) (res X)
    (h.extensionCycle a k) f l, e, map_zsmul, smul_smul,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

end AllowableExact

end CatLib
