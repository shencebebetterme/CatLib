/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:28:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodMatching
public import CatLib.FusionCategory.Frobenius.DiskPeriod

/-! # Placing a four-disk fiber into the invariant bar chains -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory MonObj Limits ColoredBraid BraidCoinvariants
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)
local notation "P" => IndTensor.pair


open IndAlgebra Dilation
variable (F : I → C) [HasBiproduct F] {n m l j : ℕ}
local notation "Q" => (⨁ F)
local notation "T" => total Q

/-- The map associated with a single word into the ind-algebra. -/
def slot (w : Fin n → I) : (J).obj (word F w) ⟶ T :=
  (J).map (toQuotient F w) ≫ IndAlgebra.incl Q n

def pieceSlot (n : ℕ) (c : I → ℕ) : (J).obj (piece F n c) ⟶ T :=
  (J).map (fromPiece F n c) ≫ IndAlgebra.incl Q n

theorem slot_factor (w : Fin n → I) :
    slot F w = (J).map (wordQuotient F w) ≫ pieceSlot F n (content w) := by
  rw [slot,pieceSlot,← Functor.map_comp_assoc,wordQuotient_fromPiece]

theorem slot_scale (w : Fin n → I) (i : I) :
    slot F w ≫ scale F i = (2 : ℂ) ^ content w i • slot F w := by
  have hw : content w ∈ contents I n := Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  rw [slot,Category.assoc,scale,IndAlgebra.incl,Sigma.ι_comp_desc,Preadditive.comp_sum,
    Finset.sum_eq_single_of_mem _ hw]
  · rw [Linear.comp_smul,← Functor.map_comp_assoc,toQuotient_projector,ite_eq_left rfl]
  · intro c _ hc
    rw [Linear.comp_smul,← Functor.map_comp_assoc,toQuotient_projector,
      ite_eq_right hc.symm,Functor.map_zero,zero_comp,smul_zero]

variable (a : Fin n → I) (b : Fin m → I) (d : Fin l → I) (e : Fin j → I)

abbrev fourSource := ((word F a ⊗ word F b) ⊗ word F d) ⊗ word F e

def fourPoint : (J).obj (fourSource F a b d e) ⟶ ((T ⊗ T) ⊗ T) ⊗ T :=
  P (P (P (slot F a) (slot F b)) (slot F d)) (slot F e)

def fourChains : (𝟙_ C ⟶ fourSource F a b d e) →ₗ[ℂ] Hochschild.ChainsThree T :=
  (Linear.rightComp ℂ _ (fourPoint F a b d e)).comp ((J).mapLinearMap ℂ)

omit [Fintype I] in
theorem fourChains_eq (v) :
    fourChains F a b d e v = (J).map v ≫ fourPoint F a b d e := rfl

theorem fourPoint_scale (i : I) :
    fourPoint F a b d e ≫ Hochschild.Bar.mapWord (scale F i) 3 =
      (2 : ℂ) ^ (content a i + content b i + content d i + content e i) •
        fourPoint F a b d e := by
  let s := scale F i
  change fourPoint F a b d e ≫ IndTensor.push
    (IndTensor.push (IndTensor.push s s) s) s = _
  simp only [s,fourPoint,IndTensor.pair_push,slot_scale,IndTensor.pair_smul_left,
    IndTensor.pair_smul_right,smul_smul,pow_add]
  congr 1
  ac_rfl

theorem fourChains_degree (p : PivotalStructure C) (v : 𝟙_ C ⟶ fourSource F a b d e) :
    fourChains F a b d e v ∈ space (chainScale F p 3)
      (content a + content b + content d + content e) := by
  intro i
  change fourChains F a b d e v ≫ Hochschild.Bar.mapWord (scale F i) 3 =
      (2 : ℂ) ^ (content a i + content b i + content d i + content e i) • fourChains F a b d e v
  rw [fourChains_eq,Category.assoc,fourPoint_scale,Linear.comp_smul]

abbrev fourSystem : System C :=
  (((single F a).tensor (single F b)).tensor (single F d)).tensor (single F e)

def fourPieces : (𝟙_ C ⟶ (fourSystem F a b d e).target) →ₗ[ℂ] Hochschild.ChainsThree T :=
  (Linear.rightComp ℂ _ (P (P (P (pieceSlot F n (content a)) (pieceSlot F m (content b)))
    (pieceSlot F l (content d))) (pieceSlot F j (content e)))).comp ((J).mapLinearMap ℂ)

theorem fourChains_factor (v : 𝟙_ C ⟶ fourSource F a b d e) :
    fourChains F a b d e v = fourPieces F a b d e (v ≫ (fourSystem F a b d e).quotient) := by
  change (J).map v ≫ fourPoint F a b d e = (J).map (v ≫
    (((wordQuotient F a ⊗ₘ wordQuotient F b) ⊗ₘ wordQuotient F d) ⊗ₘ wordQuotient F e)) ≫
      P (P (P (pieceSlot F n (content a)) (pieceSlot F m (content b)))
        (pieceSlot F l (content d))) (pieceSlot F j (content e))
  rw [Functor.map_comp,Category.assoc,IndTensor.pair_pre,IndTensor.pair_pre,
    IndTensor.pair_pre,← slot_factor,← slot_factor,← slot_factor,← slot_factor]
  rfl

theorem fourPieces_degree (p : PivotalStructure C) (v : 𝟙_ C ⟶ (fourSystem F a b d e).target) :
    fourPieces F a b d e v ∈ space (chainScale F p 3)
      (content a + content b + content d + content e) := by
  obtain ⟨u,rfl⟩ := (fourSystem F a b d e).onto _ v
  rw [← fourChains_factor]
  exact fourChains_degree F a b d e p u

end CatLib.Frobenius.Disk
