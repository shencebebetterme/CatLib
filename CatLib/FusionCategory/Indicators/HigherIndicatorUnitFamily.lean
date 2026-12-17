/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SecondIndicatorUnitFamily

/-! # The unit summand in the higher indicator calculation

Resolving a natural family on the tensor unit gives a finite family of
vectors and covectors which sums to the identity on the unit multiplicity
space. The same vectors resolve the component of the inducing family.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- Resolve the unit portion of S by maps to and from the actual tensor
unit. These maps recover both the incoming forms and the end family. -/
theorem unitFamily_resolution (S : C) : ∃ n : ℕ, ∃ a : Fin n → (𝟙_ C ⟶ S),
    ∃ b : Fin n → (S ⟶ 𝟙_ C), (∀ f : 𝟙_ C ⟶ S, ∑ j, (f ≫ b j) ≫ a j = f) ∧
    ∀ V : C, (unitFamily k V).app S = ∑ j, V ◁ b j ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a j ▷ V := by
  classical
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k S
  let u := fusionUnitClass (C := C) k
  let B (j : Fin n) := (v j).rep
  let ι j := biproduct.ι B j ≫ e.inv
  let π j := e.hom ≫ biproduct.π B j
  let iso (j : Fin n) (h : v j = u) : B j ≅ 𝟙_ C := (eqToIso (congrArg SimpleClass.rep h)) ≪≫ fusionUnitClassRepIso k
  let a j := if h : v j = u then (iso j h).inv ≫ ι j else 0
  let b j := if h : v j = u then π j ≫ (iso j h).hom else 0
  refine ⟨n, a, b, ?_, ?_⟩
  · intro f
    have total : ∑ j, π j ≫ ι j = 𝟙 S := by
      simp only [π, ι, Category.assoc, ← Preadditive.comp_sum]
      simp_rw [← Category.assoc (biproduct.π B _)]; rw [← Preadditive.sum_comp, biproduct.total]
      simp
    calc
      _ = ∑ j, f ≫ π j ≫ ι j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : v j = u
        · simp [a, b, h]
        · have z : f ≫ π j = 0 := by
            let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
            by_contra hn
            have : IsIso (f ≫ π j) := (isIso_iff_nonzero _).mpr hn
            exact h (by simpa [u, B, fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso (f ≫ π j)).symm⟩)
          simp [a, b, h, ← Category.assoc, z]
      _ = _ := by rw [← Preadditive.comp_sum, total, Category.comp_id]
  · intro V
    let s := endCounitSection k V
    have fam : inductionEndEquiv k V V s = unitFamily k V := Equiv.apply_symm_apply _ _
    rw [← fam, endFamily_sum k s e, fam]
    apply Finset.sum_congr rfl
    intro j _
    change V ◁ π j ≫ (unitFamily k V).app (B j) ≫ ι j ▷ V = _
    by_cases h : v j = u
    · let d := iso j h
      have eq : (unitFamily k V).app (B j) =
          V ◁ d.hom ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ d.inv ▷ V := by
        have natural : V ◁ d.hom ≫ (unitFamily k V).app (𝟙_ C) = (unitFamily k V).app (B j) ≫ d.hom ▷ V :=
          (unitFamily k V).naturality _
        calc
          _ = ((unitFamily k V).app (B j) ≫ d.hom ▷ V) ≫ d.inv ▷ V := by
            simp [← comp_whiskerRight]
          _ = _ := by rw [← natural, unitFamily_app_unit]; simp only [Category.assoc]
      simp only [a, b, h, dite_true, eq, whiskerLeft_comp, comp_whiskerRight, Category.assoc, d]
    · rw [unitFamily_app_other k V (B j) (by simpa [B] using h)]
      simp [a, b, h]

end CatLib
