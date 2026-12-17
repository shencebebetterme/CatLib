/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:10:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPairs
public import CatLib.FusionCategory.Frobenius.DiskInternal

/-! # The two endpoint braids on the block of four disk words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type} [Fintype I] (F : I → C) {n m l j : ℕ}
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (a : Fin n → I) (b : Fin m → I) (d : Fin l → I) (e : Fin j → I)
local notation "A" => word F a
local notation "B" => word F b
local notation "D" => word F d
local notation "E" => word F e
local notation "θ" => t.θ.hom.app

/-- The two disks in the middle. -/
def loopZero (n m l j : ℕ) : GroupOn (n+m+l+j) :=
  front (n+m+l) j (lastFull (m+l) (n+m+l))

/-- The first two disks in chain order. -/
def loopOne (n m l j : ℕ) : GroupOn (n+m+l+j) :=
  front (n+m+l) j (front (n+m) l (fullTwist (n+m)))

def fourLayout : Layout F (fourSource F a b d e) :=
  ⟨_,joined a b d e,(fourIso a b d e F).hom⟩

include ht in
theorem zero_action : Follows (fourLayout F a b d e)
    (loopZero n m l j) (middle t A B D E) :=
  (suffix_action F t ht a b d).more e

omit [Fintype I] in
theorem first_eq : first t A B D E = θ (A ⊗ B) ▷ D ▷ E := by
  erw [first,← associator_naturality_left_assoc,Iso.hom_inv_id,Category.comp_id]

include ht in
theorem one_action : Follows (fourLayout F a b d e)
    (loopOne n m l j) (first t A B D E) := by
  rw [first_eq]
  exact ((pair_action F t ht a b).more d).more e

end CatLib.Frobenius.Disk
