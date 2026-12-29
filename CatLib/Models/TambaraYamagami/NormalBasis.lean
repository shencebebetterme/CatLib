/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:39:39 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.FusionCategory.FSymbol.UnitalGauge
public import CatLib.FusionCategory.FusionMultiplicity.Realization
public import CatLib.Models.TambaraYamagami.Classification
public import CatLib.Models.TambaraYamagami.Hexagon
public import CatLib.Models.TambaraYamagami.Realization

/-! # Standard trivalent bases inside arbitrary Tambara–Yamagami categories

Apply the existing normal form of the pentagon to the trivalent inclusions
in the given fusion category. This keeps the original simple objects, even
if the hom universe is larger than the label universe. On the concrete
graded-space model the standard vertices already have this form. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory FSymbol
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A complete unital trivalent basis in Tambara–Yamagami normal form. -/
structure NormalBasis (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (C : Type*) [CategoryTheory.Category C] [FusionCategory ℂ C] where
  χ : A → A → ℂˣ
  τ : ℂ
  pair : IsParameterPair χ τ
  basis : Realization ℂ C (allowed (A:=A))
  unitIso : 𝟙_ C ≅ basis.X (.grp 0)
  unital : basis.IsUnital (.grp 0) unitIso
  generates : basis.Generates
  associator : basis.fSymbol = fSymbol χ τ

namespace NormalBasis
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {C : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]

attribute [instance] NormalBasis.pair

/-- The original one-slot recoupling on finite graded vector spaces has
its supplied associator in the canonical line basis. -/
def standard (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ] :
    NormalBasis A (Category χ τ) where
  χ := χ
  τ := τ
  pair := inferInstance
  basis := (recoupling χ τ).realization (fun a b c => rules_allows a b c ())
  unitIso := Iso.refl _
  unital := (recoupling χ τ).realization_unital (M:=allowed) (fun a b c => rules_allows a b c ())
  generates := (recoupling χ τ).realization_generates (M:=allowed)
    (fun a b c => rules_allows a b c ())
  associator := (recoupling χ τ).realization_fSymbol (M:=allowed)
    (fun a b c => rules_allows a b c ())

theorem system (P : Realization ℂ C (allowed (A:=A))) : IsFusionSystem P.fSymbol where
  supported := P.fSymbol_supported
  row a b c d x hx hd := by
    have w := P.fSymbol_isInverse.1 a b c d x x
    rw [ite_eq_left ⟨rfl,hx,hd⟩] at w
    by_contra! z
    simp [z] at w
  pentagon a b c d e x p z t _ _ _ _ _ _ := P.fSymbol_pentagon a b c d e x p z t

theorem of_basis (P : Realization ℂ C (allowed (A:=A))) (ε : 𝟙_ C ≅ P.X (.grp 0))
    (u : P.IsUnital (.grp 0) ε) (p : P.Generates) :
    ∃ Q : NormalBasis A C, Q.basis.X = P.X := by
  obtain ⟨χ,τ,hp,eq⟩ := (system P).normalForm
  have hn : Normalized allowed (.grp 0) (fSymbol χ τ) := fun a b d h =>
    (fSymbol_triangle χ τ a b d b h).trans (ite_eq_left rfl)
  obtain ⟨v,hv,h⟩ := exists_unital_gauge (P.fSymbol_normalized u) hn
    (fun a => (u.fusion_left a a).mpr rfl) (fun a => (u.fusion_right a a).mpr rfl)
    ((gauge_eq_recoupling _ _).trans eq)
  exact ⟨⟨χ,τ,hp,P.rescale v,ε,u.rescale P hv,p.rescale v,(P.rescale_fSymbol v).trans h⟩,rfl⟩

/-- Normalize a category with the specified fusion rules, preserving the
prescribed labels on simple isomorphism classes. -/
theorem of_labels (e : Label A ≃ SimpleClass C)
    (hm : ∀ a b c, fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep = fusion a b c) :
    ∃ Q : NormalBasis A C, Q.basis.X = fun a => (e a).rep := by
  have hu : e (.grp 0) = fusionUnitClass ℂ := by
    let := SimpleClass.fintype ℂ C
    obtain ⟨b,hb⟩ := e.surjective (fusionUnitClass ℂ)
    have t := simpleFusionMatrix_unitColumn ℂ (e (.grp 0)) (e b)
    rw [← hb] at t
    change (fusionMultiplicity ℂ (e (.grp 0)).rep (e b).rep (e b).rep : ℤ) = _ at t
    rw [hm,fusion_grp_zero_left,ite_eq_left rfl,Nat.cast_one] at t
    split at t
    · exact (by assumption : e b = e (.grp 0)).symm.trans hb
    · contradiction
  obtain ⟨P,ε,u,p,hX⟩ := Realization.of_numbering (k:=ℂ) (N:=allowed) e (.grp 0) hu
    (by simp [allowed]) (by simp [allowed]) (by
      intro a b c
      rw [hm]
      split
      · exact fusion_eq_one_of_ne_zero (by assumption)
      · exact not_not.mp (by assumption))
  obtain ⟨Q,hQ⟩ := of_basis P ε u p
  exact ⟨Q,hQ.trans hX⟩

theorem multiplicity (P : NormalBasis A C) (a b c : Label A) :
    fusionMultiplicity ℂ (P.basis.X a) (P.basis.X b) (P.basis.X c) = fusion a b c := by
  rw [P.basis.multiplicity]
  split
  · exact (fusion_eq_one_of_ne_zero (by assumption)).symm
  · exact Eq.symm (not_not.mp (by assumption))

end NormalBasis
end CatLib.TambaraYamagami
