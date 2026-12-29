/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:15:10 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ScaleIso
public import CatLib.CategoryTheory.Monoidal.RelativePairCrossing
public import CatLib.FusionCategory.Fibonacci.Equations
public import CatLib.FusionCategory.Finiteness.Transformations

/-! # Normalizing a crossing with a Fibonacci generator

If a simple object commutes with a Fibonacci generator and their tensor
product is simple, normalize the crossing by the trivalent vertex. The
pentagon forces the coefficient from the two trivalent vertices to the
vacuum channel to be nonzero. This forces the vacuum normalization too.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeHalfBraiding Category
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace CrossingSquare
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y Z A : C} {s : X ⊗ Y ≅ Y ⊗ X} {t : X ⊗ Z ≅ Z ⊗ X}

theorem of_whiskerLeft (v : X ⊗ A ≅ A ⊗ X) [(tensorLeft A).Faithful] {f : Y ⟶ Z}
    (h : CrossingSquare (crossTests v s) (crossTests v t) (A ◁ f)) :
    CrossingSquare s t f := by
  unfold CrossingSquare at h
  simp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc] at h
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc] at h
  simp only [cancel_epi,cancel_mono] at h
  exact (tensorLeft A).map_injective h

variable {k : Type*} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] {f g : Y ⟶ Z}

theorem add (a : CrossingSquare s t f) (b : CrossingSquare s t g) :
    CrossingSquare s t (f + g) := by
  unfold CrossingSquare at *
  rw [MonoidalPreadditive.whiskerLeft_add,MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp,Preadditive.comp_add,a,b]

theorem smul (r : k) (a : CrossingSquare s t f) : CrossingSquare s t (r • f) := by
  unfold CrossingSquare at *
  rw [MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul,a]

end CrossingSquare

namespace Fibonacci.Split
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A X : C} (S : Split A)
  (s : X ⊗ A ≅ A ⊗ X)

/-- The trivalent channel determines the vacuum channel. -/
theorem cross_cup [Simple A] (d : fusionFPDim ℂ A = φ)
    (h : CrossingSquare s (crossTests s s) S.tr) :
    CrossingSquare (ρ_ X ≪≫ (λ_ X).symm) (crossTests s s) S.cup := by
  let := faithful_tensorLeft_of_nonzero ℂ A (Simple.not_isZero _)
  obtain ⟨D⟩ := S.data d
  have c := D.solve.2.2.2.2
  have ll : CrossingSquare s (crossTests (crossTests s s) s) S.ll :=
    h.comp (by simpa only [tensorHom_id] using h.tensor (CrossingSquare.refl s))
  have rr : CrossingSquare s (crossTests (crossTests s s) s) S.rr :=
    h.comp ((show CrossingSquare (crossTests s s) (crossTests s (crossTests s s)) (A ◁ S.tr) by
      simpa only [id_tensorHom] using (CrossingSquare.refl s).tensor h).comp
        (CrossingSquare.associator s s s).symm)
  have l : CrossingSquare s (crossTests (crossTests s s) s) S.l := by
    have e := (rr.add (ll.smul (-D.d))).smul D.c⁻¹
    rwa [D.stay,neg_smul,add_neg_cancel_right,inv_smul_smul₀ c] at e
  have r : CrossingSquare s (crossTests (crossTests s s) s) S.r :=
    D.move.symm ▸ (l.smul D.a).add (ll.smul D.b)
  apply CrossingSquare.of_whiskerLeft s
  have t := ((CrossingSquare.right_unit s).comp r).comp (CrossingSquare.associator s s s)
  simpa [Split.r] using t

open Semisimple Limits

variable [Simple X] [Simple (A ⊗ X)]

/-- The only channel from the mixed simple to two copies of the
Fibonacci generator tensored with the complementary simple is the
trivalent channel. -/
theorem mixed_span (d : fusionFPDim ℂ A = φ) (f : A ⊗ X ⟶ (A ⊗ A) ⊗ X) :
    ∃ z : ℂ, f = z • S.tr ▷ X := by
  have z : f ≫ S.cap ▷ X ≫ (λ_ X).hom = 0 := by
    by_contra n
    let := isIso_of_hom_simple n
    have h := fusionFPDim_iso ℂ (asIso (f ≫ S.cap ▷ X ≫ (λ_ X).hom))
    rw [fusionFPDim_tensor,d] at h
    exact ((lt_mul_of_one_lt_left (fusionFPDim_pos_of_nonzero ℂ _ (Simple.not_isZero X))
      Real.one_lt_goldenRatio).ne' h)
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ S.mul ▷ X)
  refine ⟨a,?_⟩
  have t := S.resolve f
  rwa [z,zero_comp,zero_add,← ha,Linear.smul_comp,id_comp] at t

include s in
/-- Scale any initial exchange so that it respects the trivalent vertex. -/
theorem exists_cross_tr (d : fusionFPDim ℂ A = φ) :
    ∃ u : X ⊗ A ≅ A ⊗ X, CrossingSquare u (crossTests u u) S.tr := by
  let f := s.inv ≫ X ◁ S.tr ≫ (crossTests s s).hom
  obtain ⟨z,e⟩ := S.mixed_span d f
  have nz : z ≠ 0 := by
    intro hz
    have t : f ≫ (crossTests s s).inv ≫ X ◁ S.mul ≫ s.hom = 𝟙 _ := by
      simp [f,← whiskerLeft_comp_assoc,S.tr_mul]
    rw [e,hz,zero_smul,zero_comp] at t
    exact id_nonzero _ t.symm
  have h : X ◁ S.tr ≫ (crossTests s s).hom = z • (s.hom ≫ S.tr ▷ X) := by
    simpa [f,Linear.comp_smul] using congrArg (s.hom ≫ ·) e
  refine ⟨scaleIsoByUnit (Units.mk0 z nz)⁻¹ s,?_⟩
  unfold CrossingSquare
  have h' := h
  simp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom] at h'
  simp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
    scaleIsoByUnit,Units.val_inv_eq_inv_val,Units.val_mk0,MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight,Linear.comp_smul,Linear.smul_comp,h',inv_smul_smul₀ nz]

end Fibonacci.Split
end CatLib
