/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:47:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FinitePeriods
public import CatLib.FusionCategory.Frobenius.FixedColumn
public import CatLib.FusionCategory.Frobenius.DiskFixed

/-! # The four-disk value of a group cocycle

Once the motions of the disk words are realized, descent produces a
unique value on the four pieces. No choice of invariant lifts is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C)
local notation "P" => IndTensor.pair

open groupCohomology Boundary Sphere

variable (t : BraidingTwist C) (c : I → ℕ)
    {r : ℕ} {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V)

/-- Coordinates for one central four-point sphere. -/
structure Attachment (f : Ordered r 4 →* G) where
  n : ℕ
  m : ℕ
  l : ℕ
  j : ℕ
  a : Fin n → I
  b : Fin m → I
  d : Fin l → I
  e : Fin j → I
  degree : c = content a + content b + content d + content e
  z : V ≃ₗ[ℂ] (𝟙_ C ⟶ fourSource F a b d e)
  internal : (fourSystem F a b d e).Internal σ f z
  left : ∀ v, z (σ (f (Four.zero r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ middle t (word F a) (word F b) (word F d) (word F e)) ≫ (fourSystem F a b d e).quotient
  right : ∀ v, z (σ (f (Four.one r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ first t (word F a) (word F b) (word F d) (word F e)) ≫ (fourSystem F a b d e).quotient

namespace Attachment

variable {F t c σ} {f : Ordered r 4 →* G} (L : Attachment F t c σ f)
    (hr : 0 < r) (N : Four.Normalization (pull (Rep.of σ.dual) f))
    (b' : cocycles₁ (Rep.of σ.dual))
local notation "S" => fourSystem F L.a L.b L.d L.e


def value : Module.Dual ℂ (𝟙_ C ⟶ (S).target) :=
  ((S).descent σ f L.z N hr b' L.internal).exists.choose

theorem value_eq (v : V) : L.value hr N b' (L.z v ≫ (S).quotient) = N.period (restrict b' f) v :=
  ((S).descent σ f L.z N hr b' L.internal).exists.choose_spec v

omit [BraidedCategory C] in
private theorem fixed_iff {X : C} (g : X ⟶ X) [IsIso g] (x : 𝟙_ C ⟶ X)
    (hx : x ≫ g = x) (y : 𝟙_ C ⟶ X) : y ≫ g = x ↔ y = x := by
  exact (iff_of_eq (congrArg (fun r => y ≫ g = r) hx.symm)).trans (cancel_mono g)

local notation "col" => Hochschild.pair

theorem separate (ss : (pull (Rep.of σ.dual) f).ρ.IsSemisimpleRepresentation)
    (v : 𝟙_ C ⟶ part F (idx L.a)) (w : 𝟙_ C ⟶ part F (idx L.b))
    (y : 𝟙_ C ⟶ part F (idx L.d)) (u : 𝟙_ C ⟶ part F (idx L.e)) :
    L.value hr N b' (col (col (col v w) y) u) = 0 := by
  let x := col (col (col v w) y) u
  obtain ⟨j,hj⟩ := (S).onto _ x
  obtain ⟨i,rfl⟩ := L.z.surjective j
  refine Four.quotient_zero σ f (fun k => L.z k ≫ (S).quotient) x N ss b' i hj ?_ ?_
    (L.value hr N b') (L.value_eq hr N b')
  · intro k
    erw [L.left,Category.assoc,middle_natural t (wordQuotient F L.a)
      (wordQuotient F L.b) (wordQuotient F L.d) (wordQuotient F L.e),← Category.assoc]
    exact fixed_iff _ _ (middle_fixed t v w y u) _
  · intro k
    erw [L.right,Category.assoc,first_natural t (wordQuotient F L.a)
      (wordQuotient F L.b) (wordQuotient F L.d) (wordQuotient F L.e),← Category.assoc]
    exact fixed_iff _ _ (first_fixed t v w y u) _

end Attachment

end CatLib.Frobenius.Disk
