/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:22:07 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Connecting
public import CatLib.CategoryTheory.Homological.Bar.DegreeZero

/-! # The relative long exact sequence and dimension shifting

This is Theorem 2.9 of Faitg–Gainutdinov–Schweigert in the
contravariant variable. Pullback is induced by the actual bar map
and the connecting morphism has the sign of that theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Bar
variable {C : Type*} [Category* C] [Abelian C] {G : C ⥤ C} (ε : G ⟶ 𝟭 C)
  (k : Type*) [CommRing k] [Linear k C] {X Y N : C}

/-- The pullback in degree zero is ordinary precomposition. -/
theorem precompClass_zero (q : Y ⟶ X) (f : X ⟶ N) :
    precompClass ε k N q 0 ((augmented ε X).zeroClass k N f) =
      (augmented ε Y).zeroClass k N (q ≫ f) := by
  rw [Augmented.zeroClass_apply, Augmented.zeroClass_apply]
  apply precompClass_apply
  change G.map q ≫ ε.app X ≫ f = ε.app Y ≫ q ≫ f
  rw [← assoc, ε.naturality]
  exact assoc _ _ _

end Bar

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

theorem exact_connect :
    Function.Exact (precompClass (ε) k N i n) (h.connect a k N n) := by
  intro x
  rw [connect, LinearMap.neg_apply, neg_eq_zero]
  exact h.exact_snake a k N n x

theorem connect_exact :
    Function.Exact (h.connect a k N n) (precompClass (ε) k N q (n+1)) := by
  intro x
  rw [h.snake_exact a k N n x]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by rw [connect, LinearMap.neg_apply, map_neg, neg_neg]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by rw [connect, LinearMap.neg_apply, map_neg]⟩

variable [U.Faithful]

include h in
theorem precomp_injective : Function.Injective (precompClass (ε) k N q 0) := by
  let := h.epi
  intro x y he
  obtain ⟨f, rfl⟩ := (Augmented.zeroClass_bijective k (resolution a Z) N).surjective x
  obtain ⟨g, rfl⟩ := (Augmented.zeroClass_bijective k (resolution a Z) N).surjective y
  erw [precompClass_zero, precompClass_zero] at he
  exact congrArg ((R Z).zeroClass k N)
    ((cancel_epi q).mp ((Augmented.zeroClass_bijective k (resolution a Y) N).injective he))

/-- The full sequence, with its initial zero and all three positions
of the repeated pattern. -/
theorem long_exact :
    Function.Injective (precompClass (ε) k N q 0) ∧
    (∀ j, Function.Exact (precompClass (ε) k N q j) (precompClass (ε) k N i j)) ∧
    (∀ j, Function.Exact (precompClass (ε) k N i j) (h.connect a k N j)) ∧
    ∀ j, Function.Exact (h.connect a k N j) (precompClass (ε) k N q (j+1)) :=
  ⟨h.precomp_injective a k N, h.exact_mid a k N, h.exact_connect a k N, h.connect_exact a k N⟩

end AllowableExact

end CatLib
