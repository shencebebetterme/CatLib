/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SecondIndicatorTrace
public import CatLib.FusionCategory.Indicators.FrobeniusSchur

/-! # Evaluating the unit-supported family

The squared-twist calculation only uses the part of the dual tensor
square isomorphic to copies of the tensor unit. For a simple input
this multiplicity is at most one.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

omit [IsAlgClosed k] in
include k in
private theorem tensor_simple_ext (V S : C) {Y : C} {f g : V ⊗ S ⟶ Y}
    (h : ∀ (j : SimpleClass C) (a : j.rep ⟶ S), V ◁ a ≫ f = V ◁ a ≫ g) : f = g := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k S
  let B (j : Fin n) := (v j).rep
  let π j := e.hom ≫ biproduct.π B j
  let ι j := biproduct.ι B j ≫ e.inv
  have total : ∑ j, π j ≫ ι j = 𝟙 S := by
    simp only [π, ι, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]; rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have eq : V ◁ (∑ j, π j ≫ ι j) ≫ f = V ◁ (∑ j, π j ≫ ι j) ≫ g := by
    simp only [whiskerLeft_sum, whiskerLeft_comp, Preadditive.sum_comp, Category.assoc]
    exact Finset.sum_congr rfl fun j _ => congrArg (V ◁ π j ≫ ·) (h (v j) (ι j))
  simpa [total] using eq

/-- No tensor-unit summand gives the zero component of the unit family. -/
theorem unitFamily_app_of_hom_zero (V S : C) (hz : ∀ f : 𝟙_ C ⟶ S, f = 0) :
    (unitFamily k V).app S = 0 := by
  apply tensor_simple_ext k V S
  intro j a
  by_cases h : j = fusionUnitClass k
  · subst j
    let e := fusionUnitClassRepIso (C := C) k
    have ha : a = 0 := (cancel_epi e.inv).mp (by simp [hz (e.inv ≫ a)])
    simp [ha]
  · have eq := (unitFamily k V).naturality a
    change V ◁ a ≫ (unitFamily k V).app S = (unitFamily k V).app j.rep ≫ a ▷ V at eq
    rw [eq, unitFamily_app_other k V j.rep (by simpa using h), zero_comp, comp_zero]

/-- If a spans all incoming maps from the unit and b is its retraction,
the component on S is precisely the single normalized cup-cap term. -/
theorem unitFamily_app_of_span (V S : C) (a : 𝟙_ C ⟶ S) (b : S ⟶ 𝟙_ C)
    (ab : a ≫ b = 𝟙 _) (span : ∀ f : 𝟙_ C ⟶ S, ∃ c : k, f = c • a) :
    (unitFamily k V).app S = V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V := by
  apply tensor_simple_ext k V S
  intro j g
  by_cases uj : j = fusionUnitClass k
  · subst j
    let e := fusionUnitClassRepIso (C := C) k
    apply (cancel_epi (V ◁ e.inv)).mp
    rw [← Category.assoc, ← whiskerLeft_comp, ← Category.assoc, ← whiskerLeft_comp]
    obtain ⟨c, hc⟩ := span (e.inv ≫ g)
    rw [hc]
    have natural : V ◁ a ≫ (unitFamily k V).app S = (unitFamily k V).app (𝟙_ C) ≫ a ▷ V :=
      (unitFamily k V).naturality a
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rw [natural, unitFamily_app_unit, ← Category.assoc (V ◁ a), ← whiskerLeft_comp, ab,
      whiskerLeft_id, Category.id_comp, Category.assoc]
  · have eq : V ◁ g ≫ (unitFamily k V).app S = (unitFamily k V).app j.rep ≫ g ▷ V :=
      (unitFamily k V).naturality g
    have gb : g ≫ b = 0 := by
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
      by_contra hn
      have : IsIso (g ≫ b) := (isIso_iff_nonzero _).mpr hn
      exact uj (by simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨asIso (g ≫ b)⟩)
    rw [eq, unitFamily_app_other k V j.rep (by simpa using uj), zero_comp,
      ← Category.assoc (V ◁ g), ← whiskerLeft_comp, gb, MonoidalPreadditive.whiskerLeft_zero, zero_comp]

/-- Currying identifies the unit channel of the dual tensor square with
the space of bilinear forms. -/
def dualSquareForms (V : C) :
    (𝟙_ C ⟶ (Vᘁ : C) ⊗ (Vᘁ : C)) ≃ₗ[k] (V ⟶ (Vᘁ : C)) :=
  (tensorRightHomLinearEquiv k (𝟙_ C) V (Vᘁ : C) (Vᘁ : C)).symm ≪≫ₗ
    Linear.homCongr k (λ_ V) (Iso.refl _)

/-- The unit-supported family on a self-dual simple's dual square is
given by any normalized pair of maps to and from the tensor unit. -/
theorem unitFamily_dualSquare_of_normalized (V : C) [Simple V] (e : V ≅ Vᘁ)
    (a : 𝟙_ C ⟶ (Vᘁ : C) ⊗ (Vᘁ : C)) (b : (Vᘁ : C) ⊗ (Vᘁ : C) ⟶ 𝟙_ C)
    (ab : a ≫ b = 𝟙 _) :
    (unitFamily k V).app ((Vᘁ : C) ⊗ (Vᘁ : C)) =
      V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V := by
  have na : a ≠ 0 := by
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    intro h
    exact id_nonzero _ (by simpa [h] using ab.symm)
  have dim : Module.finrank k (𝟙_ C ⟶ (Vᘁ : C) ⊗ (Vᘁ : C)) = 1 :=
    (dualSquareForms k V).finrank_eq.trans
      ((Linear.homCongr k (Iso.refl V) e.symm).finrank_eq.trans (finrank_endomorphism_simple_eq_one k V))
  apply unitFamily_app_of_span k V _ a b ab
  intro f
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' a na).mp dim f
  exact ⟨c, hc.symm⟩

/-- The unit block of the squared inverse twist vanishes on every simple
which is not isomorphic to its dual. -/
theorem inverseTwistSquare_unitCut_nonselfDual [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) (V : C) [Simple V] (h : ¬ Nonempty (V ≅ Vᘁ)) :
    let u := (t.θ.inv.app (centralInductionObj k V)).f
    quantumDimension k ((endCounitSection k V ≫ u ≫ u ≫ endCounit k V) ≫ p.iso.hom.app V) = 0 := by
  intro u
  let : Simple (Vᘁ : C) := simple_rightDual k V
  have dim : Module.finrank k (𝟙_ C ⟶ (Vᘁ : C) ⊗ (Vᘁ : C)) = 0 :=
    (dualSquareForms k V).finrank_eq.trans (finrank_hom_simple_simple_eq_zero_of_not_iso k fun e => h ⟨e⟩)
  let : Subsingleton (𝟙_ C ⟶ (Vᘁ : C) ⊗ (Vᘁ : C)) := Module.finrank_zero_iff.mp dim
  have tr := inverseTwistSquare_unitCut k p t ht V
  dsimp only at tr
  rw [unitFamily_app_of_hom_zero k V _ (fun f => Subsingleton.elim f 0)] at tr
  have hz : leftQuantumTrace ((endCounitSection k V ≫ u ≫ u ≫ endCounit k V) ≫ p.iso.hom.app V) = 0 :=
    End.ext (by simpa [rotateEndValue, tensorRightHomEquiv] using tr)
  exact (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm hz).trans (map_zero _)

end CatLib
