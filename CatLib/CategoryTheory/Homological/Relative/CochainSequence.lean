/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:20:10 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.BarSplit
public import CatLib.CategoryTheory.Homological.Relative.Precomp
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # Allowable short exact sequences induce long exact sequences

Every positive bar power splits the original sequence, so applying
the linear Yoneda functor gives exactness degree by degree.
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

include h in
theorem precomp_zero : (p₁) ≫ (p₂) = 0 := by
  rw [precomp_precomp, h.zero]
  ext j t
  change ((P) (j+1)).map (0 : X ⟶ Z) ≫ t = 0
  rw [CategoryTheory.Functor.map_zero, zero_comp]

/-- Short exactness of the sequence of cochain complexes. -/
theorem shortExact :
    (ShortComplex.mk _ _ (h.precomp_zero a k N)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  exact ((h.splitting a j).op.map ((linearYoneda k C).obj N)).shortExact

/-- The connecting map with the snake-lemma sign. -/
def snake : H X n →ₗ[k] H Z (n+1) :=
  ((h.shortExact a k N).δ n (n+1) rfl).hom

open HomologicalComplex

include h in
theorem exact_mid : Function.Exact
    (precompClass (ε) k N q n) (precompClass (ε) k N i n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ((h.shortExact a k N).homology_exact₂ n)

theorem exact_snake :
    Function.Exact (precompClass (ε) k N i n) (h.snake a k N n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((h.shortExact a k N).homology_exact₃ n (n+1) rfl)

theorem snake_exact :
    Function.Exact (h.snake a k N n) (precompClass (ε) k N q (n+1)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((h.shortExact a k N).homology_exact₁ n (n+1) rfl)

end AllowableExact

end CatLib
