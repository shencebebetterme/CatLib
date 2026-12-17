/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:38:46 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonDifferential
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Normalization at the tensor unit for scalar pentagon errors -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.DavydovYetter
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.FusionChannels CatLib.FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M R k : Type} [DecidableEq I] [DecidableEq M] {N : Rules I M}
    [CommRing R] [Field k]

/-- Only the first two unit positions are required in order to keep the
triangle identity after averaging the last argument. -/
structure Normalized (N : Rules I M) (F : Triple I M R) : Prop where
  first (a b c : I) (i : M) (hi : N.allows a b c i) (q : Path I M) :
    F N.unit a b c (a,N.unitSlot,i) q = if q = (c,i,N.unitSlot) then 1 else 0
  middle (a b c : I) (i : M) (hi : N.allows a b c i) (q : Path I M) :
    F a N.unit b c (a,N.unitSlot,i) q = if q = (b,N.unitSlot,i) then 1 else 0

variable {F : Triple I M R}

theorem Normalized.first_all (h : Normalized N F) (ha : Admissible N F)
    (a b c : I) (i : M) (q : Path I M) :
    F N.unit a b c (a,N.unitSlot,i) q =
      if q = (c,i,N.unitSlot) ∧ N.allows a b c i then 1 else 0 := by
  by_cases hi : N.allows a b c i
  · simp [hi,h.first a b c i hi q]
  simp [hi]
  by_contra hn
  have hs := (ha _ _ _ _ _ _ hn).1
  simp [Rules.leftValid,hi] at hs

theorem Normalized.middle_all (h : Normalized N F) (ha : Admissible N F)
    (a b c : I) (i : M) (q : Path I M) :
    F a N.unit b c (a,N.unitSlot,i) q =
      if q = (b,N.unitSlot,i) ∧ N.allows a b c i then 1 else 0 := by
  by_cases hi : N.allows a b c i
  · simp [hi,h.middle a b c i hi q]
  simp [hi]
  by_contra hn
  have hs := (ha _ _ _ _ _ _ hn).1
  simp [Rules.leftValid,hi] at hs

variable [Fintype I] [Fintype M]
local notation "L" => GradedVec.line k

/-- On the special fiber the additional normalization follows from the triangle
by monoidal coherence, as it does for every monoidal category. -/
theorem normalized (A : N.Recoupling k) : Normalized N A.F := by
  refine ⟨?_, A.triangle⟩
  intro a b c i hi q
  have e (X Y : A.Space) :
      (α_ (𝟙_ A.Space) X Y).hom = (λ_ X).hom ▷ Y ≫ (λ_ (X ⊗ Y)).inv := by monoidal
  have ee : Rules.assocHom A (N.tensorUnit k) (L a) (L b) =
      N.tensorHom (N.leftUnitorHom (L a)) (𝟙 (L b)) ≫ (N.leftUnitor (N.tensor (L a) (L b))).inv :=
    e (L a) (L b)
  have hvec : component (Rules.assocHom A (L N.unit) (L a) (L b)) c
      (N.leftPath N.unit a b c (a,N.unitSlot,i)) =
      N.rightPath N.unit a b c (c,i,N.unitSlot) := by
    rw [ee,component_comp]
    change component _ c (component _ c
      (N.pure _ _ a b c i
        (N.pure _ _ N.unit a a N.unitSlot N.unitGenerator (lineOne a)) (lineOne b))) = _
    rw [N.tensorHom_pure,N.leftUnitorHom_pure,N.unitCoeff_generator,one_smul,
      component_id,N.leftUnitor_inv_apply]
    rfl
  rw [← A.read_assoc,hvec,N.readRight_path]
  simp [Rules.rightValid,N.unit_left,hi,eq_comm]

theorem Normalized.defect_first (h : Normalized N F) (ha : Admissible N F)
    (b c d e x y s t : I) (i j r l m n : M) :
    defect F N.unit b c d e x y s t i j r l m n = 0 := by
  by_contra hn
  obtain ⟨h₁,h₂,h₃,_,h₅,h₆⟩ := supported_defect ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn
  simp only [N.unit_left,decide_eq_true_eq] at h₁ h₆
  obtain ⟨rfl,rfl⟩ := h₁
  obtain ⟨rfl,rfl⟩ := h₆
  apply hn
  simp [defect,h.first_all ha,h₂,h₃,h₅,ite_and,mul_ite,ite_mul,Finset.sum_ite_irrel]

theorem Normalized.defect_middle (h : Normalized N F) (ha : Admissible N F)
    (a c d e x y s t : I) (i j r l m n : M) :
    defect F a N.unit c d e x y s t i j r l m n = 0 := by
  by_contra hn
  obtain ⟨h₁,h₂,_,h₄,h₅,h₆⟩ := supported_defect ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn
  simp only [N.unit_right,N.unit_left,decide_eq_true_eq] at h₁ h₅
  obtain ⟨rfl,rfl⟩ := h₁
  obtain ⟨rfl,rfl⟩ := h₅
  apply hn
  simp [defect,h.first_all ha,h.middle_all ha,h₂,h₄,h₆,ite_and,mul_ite,ite_mul,
    Finset.sum_ite_irrel]

end CatLib.FusionMultiplicity.PentagonCoordinates
