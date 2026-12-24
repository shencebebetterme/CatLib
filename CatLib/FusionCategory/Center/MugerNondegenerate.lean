/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:46:15 +08:00
-/
module

public import CatLib.FusionCategory.Center.CounitSection
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.Modular.MugerNondegeneracy

/-! # Nondegeneracy of the Drinfeld center

The counit section of induction represents the natural family supported on
the unit. If a central object centralizes an induced object, this family at
its underlying object is the inverse half-braiding. Testing induced objects
therefore detects both the underlying simple summands and their central lifts.
See EGNO, Corollary 8.20.13.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CatLib.FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

section Induction
variable [Fintype (SimpleClass C)] (Z : Center C)

/-- The inverse crossing with an inducing object is detected by the unit-supported counit section. -/
theorem unitFamily_eq_inv_of_centralizes (V : C) (h : Centralizes Z (centralInductionObj k V)) :
    (unitFamily k V).app Z.1 = (Z.2.β V).inv := by
  let I := centralInductionObj k V
  let s := endCounitSection k V
  have mon := congrArg Center.Hom.f h
  change (Z.2.β I.1).hom ≫ (I.2.β Z.1).hom = 𝟙 _ at mon
  have ev := crossing_endCounit k I.2 (endCrossing_evaluation k V) Z.1
  have app : (unitFamily k V).app Z.1 = s ▷ Z.1 ≫ (endEvaluation k V).app Z.1 := by
    rw [← inductionEndEquiv_app, show inductionEndEquiv k V V s = unitFamily k V from Equiv.apply_symm_apply ..]
  apply (cancel_epi (Z.2.β V).hom).mp
  rw [Iso.hom_inv_id, app, ← ev, ← Category.assoc, ← Z.2.naturality s, Category.assoc]
  change Z.1 ◁ s ≫ (Z.2.β I.1).hom ≫ (I.2.β Z.1).hom ≫ Z.1 ◁ endCounit k V = 𝟙 _
  rw [← Category.assoc (Z.2.β I.1).hom, mon, Category.id_comp, ← whiskerLeft_comp]
  exact congrArg (Z.1 ◁ ·) (endCounitSection_counit k V) |>.trans (whiskerLeft_id ..)

/-- A simple summand of the underlying object of a centralizer of induction of the unit is the unit. -/
theorem simple_eq_unit_of_centralizes_inducedUnit (h : Centralizes Z (centralInductionObj k (𝟙_ C)))
    {S : C} [Simple S] (f : S ⟶ Z.1) (hf : f ≠ 0) : SimpleClass.of S = fusionUnitClass k := by
  by_contra ne
  have nat := (unitFamily k (𝟙_ C)).naturality f
  change (𝟙_ C) ◁ f ≫ _ = _ ≫ f ▷ (𝟙_ C) at nat
  rw [unitFamily_eq_inv_of_centralizes k Z _ h, unitFamily_app_other k _ S ne, zero_comp] at nat
  have zero : (𝟙_ C) ◁ f = 0 := (cancel_mono (Z.2.β (𝟙_ C)).inv).mp (by simpa using nat)
  apply hf
  apply (cancel_epi (λ_ S).hom).mp
  rw [← leftUnitor_naturality, zero, zero_comp, comp_zero]

/-- Every underlying unit map lifts to the center when the object centralizes every induced object. -/
def unitHomOfCentralizesInduction (h : ∀ V, Centralizes Z (centralInductionObj k V))
    (f : 𝟙_ C ⟶ Z.1) : 𝟙_ (Center C) ⟶ Z where
  f := f
  comm V := by
    have nat := (unitFamily k V).naturality f
    change V ◁ f ≫ _ = _ ≫ f ▷ V at nat
    rw [unitFamily_eq_inv_of_centralizes k Z V (h V), unitFamily_app_unit] at nat
    change f ▷ V ≫ (Z.2.β V).hom = ((λ_ V).hom ≫ (ρ_ V).inv) ≫ V ◁ f
    apply (cancel_mono (Z.2.β V).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, nat, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc]

end Induction

/-- The Müger center of the Drinfeld center consists exactly of finite sums of its unit. -/
theorem isMugerNondegenerate_center_of_fusion [IsFusionCategory k (Center C)] :
    IsMugerNondegenerate (Center C) := by
  let := FusionCategory.ofExisting k (Center C)
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  apply (isMugerNondegenerate_iff k).mpr
  intro i hi
  let Z := i.rep
  have tr (V : C) : Centralizes Z (centralInductionObj k V) :=
    (transparent_iff_simple k Z).mpr hi _ trivial
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k Z.1
  let W (j : Fin n) := (v j).rep
  have occurs : ∃ j, biproduct.ι W j ≫ e.inv ≠ 0 := by
    by_contra! hz
    have he : e.inv = 0 := by
      apply biproduct.hom_ext'
      intro j
      simpa using hz j
    exact id_nonzero Z (Center.ext _ _ (by change 𝟙 Z.1 = 0; simpa [he] using e.hom_inv_id.symm))
  obtain ⟨j, hj⟩ := occurs
  let f := biproduct.ι W j ≫ e.inv
  have eq := simple_eq_unit_of_centralizes_inducedUnit k Z (tr _) f hj
  let iso := (SimpleClass.repOfIso (W j)).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫
    fusionUnitClassRepIso k
  let a := unitHomOfCentralizesInduction k Z tr (iso.inv ≫ f)
  have nz : a ≠ 0 := by
    intro zero
    have h := congrArg Center.Hom.f zero
    change iso.inv ≫ f = 0 at h
    apply hj
    change f = 0
    exact (cancel_epi iso.inv).mp (h.trans (comp_zero ..).symm)
  let := FusionCategory.simpleUnit (C := Center C) k
  let := isIso_of_hom_simple nz
  exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr ⟨(asIso a).symm⟩)

/-- In characteristic zero the center is automatically fusion. -/
theorem isMugerNondegenerate_center [CharZero k] : IsMugerNondegenerate (Center C) := by
  let := fusionCategory_center k C
  exact isMugerNondegenerate_center_of_fusion k

end CatLib.FusionCenter
