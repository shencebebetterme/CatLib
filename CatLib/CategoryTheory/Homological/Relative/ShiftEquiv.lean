/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:26:37 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ProjectiveSource

/-! # Dimension shifting and the first relative extension quotient

This is Corollary 2.10 of Faitg–Gainutdinov–Schweigert.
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

variable (pY : IsProjectiveRelativeTo U Y)

include pY in
theorem connect_surjective : Function.Surjective (h.connect a k N n) := by
  intro x
  apply (h.connect_exact a k N n x).mp
  let := ModuleCat.subsingleton_of_isZero (isZero_of_projective a pY k N (Nat.succ_pos n))
  exact Subsingleton.elim _ _

include pY in
theorem connect_bijective (hn : 0 < n) : Function.Bijective (h.connect a k N n) := by
  refine ⟨?_, h.connect_surjective a k N n pY⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (h.exact_connect a k N n x).mp hx
  let := ModuleCat.subsingleton_of_isZero (isZero_of_projective a pY k N hn)
  rw [Subsingleton.elim y 0, map_zero]

/-- An inverse to the positive-degree connecting map. -/
def shiftEquiv (hn : 0 < n) : H Z (n+1) ≃ₗ[k] H X n :=
  (LinearEquiv.ofBijective _ (h.connect_bijective a k N n pY hn)).symm

/-- The degree zero connecting homomorphism on actual morphisms. -/
def quotientMap : (X ⟶ N) →ₗ[k] H Z 1 :=
  h.connect a k N 0 ∘ₗ (R X).zeroClass k N

variable [U.Faithful]

include pY in
theorem quotientMap_surjective : Function.Surjective (h.quotientMap a k N) :=
  (h.connect_surjective a k N 0 pY).comp
    (Augmented.zeroClass_bijective k (resolution a X) N).surjective

theorem ker_quotientMap :
    LinearMap.ker (h.quotientMap a k N) = LinearMap.range (Linear.leftComp k N i) := by
  ext f
  rw [LinearMap.mem_ker, quotientMap, LinearMap.comp_apply, h.exact_connect a k N 0]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := (Augmented.zeroClass_bijective k (resolution a Y) N).surjective x
    erw [precompClass_zero] at hx
    exact ⟨g, (Augmented.zeroClass_bijective k (resolution a X) N).injective hx⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, precompClass_zero (ε) k i g⟩

/-- Relative Ext in degree one as a quotient of a single Hom space. -/
def quotientEquiv :
    H Z 1 ≃ₗ[k] (X ⟶ N) ⧸ LinearMap.range (Linear.leftComp k N i) :=
  ((h.quotientMap a k N).quotKerEquivOfSurjective (h.quotientMap_surjective a k N pY)).symm.trans
    (Submodule.quotEquivOfEq _ _ (h.ker_quotientMap a k N))

end AllowableExact

end CatLib
