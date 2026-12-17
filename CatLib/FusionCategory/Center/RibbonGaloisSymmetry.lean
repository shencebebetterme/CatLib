/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:22:49 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonGenerators

/-! # Signed Galois permutations of the categorical Drinfeld-center S matrix -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped ComplexConjugate Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "S" => centerNormalizedS p r
include hs ht

/-- Field automorphisms permute normalized Hopf characters, hence the columns
of the normalized S matrix up to sign. The duality pairing fixes the square
of each proportionality constant. -/
theorem centerHopf_galois_permutation (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm L, ∃ ε : L → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i j, σ (S j i) = ε i * S j (π i)) ∧
      ∀ i, σ.toRingHom.comp (hopfLinkCharacter r i) = hopfLinkCharacter r (π i) := by
  let e := Equiv.ofBijective (hopfLinkCharacter r) (centerHopfCharacter_bijective p hs r ht)
  let aut : Equiv.Perm (GrothendieckRing (Center C) →+* ℂ) := {
    toFun := fun f => σ.toRingHom.comp f
    invFun := fun f => σ.symm.toRingHom.comp f
    left_inv := fun f => RingHom.ext fun x => σ.symm_apply_apply (f x)
    right_inv := fun f => RingHom.ext fun x => σ.apply_symm_apply (f x) }
  let π := (e.trans aut).trans e.symm
  have move (i : L) (x : GrothendieckRing (Center C)) :
      σ (hopfLinkCharacter r i x) = hopfLinkCharacter r (π i) x := by
    have h : e (π i) = aut (e i) := e.apply_symm_apply _
    exact DFunLike.congr_fun h.symm x
  let v (i : L) := ribbonSimpleDimension r i / D
  let ε (i : L) := σ (v i) / v (π i)
  have nz (i : L) : v i ≠ 0 :=
    div_ne_zero (ribbonSimpleDimension_ne_zero r i) (sphericalGlobalDimension_ne_zero p hs)
  have row (i j : L) : S j i = v i * hopfLinkCharacter r i (GrothendieckRing.of j.rep) := by
    rw [hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimension]
    change r.sMatrix ℂ j i / D = (_ / D) * (_ / ribbonSimpleDimension r i)
    rw [sMatrix_swap]
    field_simp [sphericalGlobalDimension_ne_zero p hs, ribbonSimpleDimension_ne_zero r i]
  have scale (i j : L) : σ (S j i) = ε i * S j (π i) := by
    rw [row,row,map_mul,move,← mul_assoc]
    congr 1
    exact (div_mul_cancel₀ _ (nz (π i))).symm
  have dr : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
  have orth (i : L) : (∑ j : L, S j i * S (fusionDualClass ℂ j) i) = 1 := by
    have h := congrArg (fun M : Matrix L L ℂ => M i i) (centerNormalizedS_unitary p hs r ht)
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,Complex.star_def] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro j _
    change _ * (r.sMatrix ℂ (fusionDualClass ℂ j) i / D) = conj (_ / D) * _
    rw [sMatrix_dual_left,map_div₀,dr,mul_comm]
  refine ⟨π,ε,fun i => ?_,scale,fun i => RingHom.ext (move i)⟩
  apply sq_eq_one_iff.mp
  calc
    ε i ^ 2 = ε i^2 * (∑ j : L, S j (π i) * S (fusionDualClass ℂ j) (π i)) := by rw [orth,mul_one]
    _ = σ (∑ j : L, S j i * S (fusionDualClass ℂ j) i) := by
      rw [Finset.mul_sum,map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_mul,scale,scale]
      ring
    _ = 1 := by rw [orth,map_one]

/-- The Galois action on the normalized matrix permutes its columns up to signs. -/
theorem centerNormalizedS_galois_permutation (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm L, ∃ ε : L → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, σ (S j i) = ε i * S j (π i) := by
  obtain ⟨π,ε,sign,row,_⟩ := centerHopf_galois_permutation p hs r ht σ
  exact ⟨π,ε,sign,row⟩

end CatLib.FusionCenter
