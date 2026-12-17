/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:59:54 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # Comparing squared norms over a split field

The independence of the double-dual comparison needs only scalar
endomorphisms of the simple in question. This version allows comparison
with the two vacuum contractions before extension to an algebraic closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (split : IsSplit k C)
include split

theorem squaredNormOfIso_independent_of_split {X : C} [Simple X]
    (s t : X ≅ (doubleDual C).obj X) : squaredNormOfIso k s = squaredNormOfIso k t := by
  obtain ⟨c,hc⟩ := (split X).surjective (End.of (s.hom ≫ t.inv))
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have h : c • 𝟙 X = s.hom ≫ t.inv := congrArg End.asHom hc
  have ht : c • t.hom = s.hom := by simpa [Linear.smul_comp] using h =≫ t.hom
  have hn : c ≠ 0 := by
    intro h₀
    apply id_nonzero X
    rw [← s.hom_inv_id,← ht,h₀,zero_smul,Limits.zero_comp]
  have he : scaleIso k t c hn = s := Iso.ext ht
  rw [← he]
  change (quantumDimensionLinear k X) (c • t.hom) *
    (quantumDimensionLinear k (Xᘁ : C)) (rightAdjointMate (c⁻¹ • t.inv)) =
      (quantumDimensionLinear k X) t.hom * (quantumDimensionLinear k (Xᘁ : C)) (rightAdjointMate t.inv)
  rw [show rightAdjointMate (c⁻¹ • t.inv) = c⁻¹ • rightAdjointMate t.inv by simp [rightAdjointMate],
    map_smul,map_smul]
  simp [smul_eq_mul,mul_mul_mul_comm,hn]

private theorem pairingNorm_eq_of_split {X Y : C} [Simple X] (a : ExactPairing X Y)
    (b : ExactPairing Y X) (s : X ≅ (doubleDual C).obj X) :
    pairingNorm k a b = squaredNormOfIso k s := by
  let c := HasRightDual.exact (X := X)
  let e := rightDualIso c a
  let d := @exactPairingCongrLeft C _ _ _ _ _ b e
  let z := HasRightDual.exact (X := (Xᘁ : C))
  have h : pairingNorm k c d = pairingNorm k a b := by
    have h' := pairingNorm_congr k (a := a) (b := b) e
    rw [show @exactPairingCongrRight C _ _ _ _ _ a e = c from
      exactPairingCongrRight_rightDualIso c a] at h'
    exact h'
  rw [← h,squaredNormOfIso_independent_of_split split s (rightDualIso d z),← pairingNorm_reverse]
  exact congrArg (pairingNorm k c) (exactPairingCongrRight_rightDualIso d z).symm

/-- Compare a dual pair and any simple isomorphic to its first object. -/
theorem pairingNorm_eq_of_iso_split {X Y A : C} [Simple A]
    (a : ExactPairing X Y) (b : ExactPairing Y X)
    (e : A ≅ X) (s : A ≅ (doubleDual C).obj A) :
    pairingNorm k a b = squaredNormOfIso k s := by
  have h := pairingNorm_congr k (a := b) (b := a) e
  rw [pairingNorm_swap,pairingNorm_swap k b a] at h
  rw [← h]
  exact pairingNorm_eq_of_split split _ _ s

end CatLib.FusionCenter
