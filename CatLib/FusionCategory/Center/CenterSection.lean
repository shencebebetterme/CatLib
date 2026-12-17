/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.Semisimplicity
public import CatLib.TensorCategory.Sphericalization.SphericalExtension
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # A tensor-closed section of the center gives a braiding

Suppose one chooses a central simple over each simple object, and their
products and unit stay in the chosen set. The additive subcategory they
generate is braided monoidal. Forgetting from it is a monoidal equivalence
onto the base category, so the braiding descends. -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [IsFusionCategory ℂ (Center C)]

/-- Finite sums of the selected simple central objects. -/
def centerSectionObjects (σ : SimpleClass C ↪ SimpleClass (Center C)) : ObjectProperty (Center C) :=
  fun Z => ∃ (n : ℕ) (u : Fin n → SimpleClass C), Nonempty (Z ≅ ⨁ fun j => (σ (u j)).rep)

variable (σ : SimpleClass C ↪ SimpleClass (Center C))

private theorem sectionObjects_of_support (Z : Center C)
    (hz : ∀ z : SimpleClass (Center C), z ∉ Set.range σ → Module.finrank ℂ (z.rep ⟶ Z) = 0) :
    centerSectionObjects σ Z := by
  classical
  obtain ⟨n, J, ⟨e⟩⟩ := exists_rep_decomposition ℂ Z
  have hr (j : Fin n) : J j ∈ Set.range σ := by
    by_contra hj
    let a := biproduct.ι (fun r => (J r).rep) j ≫ e.inv
    let b := e.hom ≫ biproduct.π (fun r => (J r).rep) j
    have ab : a ≫ b = 𝟙 _ := by simp [a, b]
    have hn : a ≠ 0 := by
      intro h
      exact id_nonzero (J j).rep (by rw [← ab, h, zero_comp])
    let : Nontrivial ((J j).rep ⟶ Z) := ⟨a,0,hn⟩
    exact (Module.finrank_pos (R := ℂ) (M := (J j).rep ⟶ Z)).ne' (hz _ hj)
  choose u hu using hr
  refine ⟨n, u, ⟨e ≪≫ biproduct.mapIso (fun j => eqToIso ?_)⟩⟩
  exact congrArg SimpleClass.rep (hu j).symm

/-- Closure on simple products suffices for monoidality of the entire additive
subcategory. -/
theorem centerSectionObjects_monoidal (hunit : σ (fusionUnitClass ℂ) = fusionUnitClass ℂ)
    (closed : ∀ i j z, z ∉ Set.range σ →
      Module.finrank ℂ (z.rep ⟶ (σ i).rep ⊗ (σ j).rep) = 0) :
    (centerSectionObjects σ).IsMonoidal where
  prop_unit := by
    classical
    apply sectionObjects_of_support
    intro z hz
    let e := fusionUnitClassRepIso (C := Center C) ℂ
    rw [(Linear.homCongr ℂ (Iso.refl z.rep) e.symm).finrank_eq, simpleClass_hom_finrank]
    exact ite_eq_right (fun h => hz ⟨fusionUnitClass ℂ, hunit.trans h.symm⟩)
  prop_tensor := by
    rintro X Y ⟨n, u, ⟨e⟩⟩ ⟨m, v, ⟨f⟩⟩
    apply sectionObjects_of_support
    intro z hz
    have hy := hom_finrank_map_of_decomposition ℂ f (tensorLeft X) z.rep
    refine hy.trans (Finset.sum_eq_zero fun j _ => ?_)
    have hx := hom_finrank_map_of_decomposition ℂ e (tensorRight (σ (v j)).rep) z.rep
    exact hx.trans (Finset.sum_eq_zero fun i _ => closed (u i) (v j) z hz)

section Dimensions
variable {D : Type*} [Category* D] [Abelian D] [Linear ℂ D] [LocallyFinite ℂ D]

private theorem hom_dimension_sum {X Y : D} {n m : ℕ} {A : Fin n → D} {B : Fin m → D}
    (e : X ≅ ⨁ A) (f : Y ≅ ⨁ B) : Module.finrank ℂ (X ⟶ Y) =
      ∑ i, ∑ j, Module.finrank ℂ (A i ⟶ B j) := by
  rw [((Linear.homCongr ℂ e (Iso.refl _)).trans (homFromBiproductLinearEquiv ℂ A Y)).finrank_eq,
    Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [((Linear.homCongr ℂ (Iso.refl _) f).trans (homBiproductLinearEquiv ℂ (A i) B)).finrank_eq,
    Module.finrank_pi_fintype]

end Dimensions

variable (lift : ∀ i, (σ i).rep.1 ≅ i.rep)

private def forget_section_sum {X : Center C} {n : ℕ} (u : Fin n → SimpleClass C)
    (e : X ≅ ⨁ fun j => (σ (u j)).rep) :
    X.1 ≅ ⨁ fun j => (u j).rep :=
  (Center.forget C).mapIso e ≪≫ (Center.forget C).mapBiproduct (fun j => (σ (u j)).rep) ≪≫
    biproduct.mapIso (fun j => lift (u j))

omit [IsFusionCategory ℂ (Center C)] in
include lift in
/-- Between sums of the chosen simples, every map in the base category is
already a morphism in the center. -/
theorem centerSection_forget_full :
    ((centerSectionObjects σ).ι ⋙ Center.forget C).Full where
  map_surjective {X Y} f := by
    classical
    obtain ⟨n, u, ⟨e⟩⟩ := X.2
    obtain ⟨m, v, ⟨g⟩⟩ := Y.2
    have hd : Module.finrank ℂ (X.obj ⟶ Y.obj) = Module.finrank ℂ (X.obj.1 ⟶ Y.obj.1) := by
      rw [hom_dimension_sum e g, hom_dimension_sum (forget_section_sum σ lift u e) (forget_section_sum σ lift v g)]
      simp only [simpleClass_hom_finrank, EmbeddingLike.apply_eq_iff_eq]
    let q := (Center.forget C).mapLinearMap ℂ (X := X.obj) (Y := Y.obj)
    have surj : Function.Surjective q :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (Center.forget C).map_injective
    obtain ⟨a, ha⟩ := surj f
    exact ⟨ObjectProperty.homMk a, ha⟩

omit [IsFusionCategory ℂ (Center C)] in
include lift in
/-- Every base object comes from the finite sum of the central lifts of its
simple summands. -/
theorem centerSection_forget_essSurj :
    ((centerSectionObjects σ).ι ⋙ Center.forget C).EssSurj where
  mem_essImage X := by
    obtain ⟨n, u, ⟨e⟩⟩ := exists_rep_decomposition ℂ X
    let Z := ⨁ fun j => (σ (u j)).rep
    have hZ : centerSectionObjects σ Z := ⟨n,u,⟨Iso.refl _⟩⟩
    exact ⟨⟨Z,hZ⟩, ⟨forget_section_sum σ lift u (Iso.refl Z) ≪≫ e.symm⟩⟩

omit [IsFusionCategory ℂ (Center C)] in
include lift in
/-- The restricted forgetful functor is an equivalence. -/
theorem centerSection_forget_isEquivalence :
    ((centerSectionObjects σ).ι ⋙ Center.forget C).IsEquivalence := by
  let := centerSection_forget_full σ lift
  let := centerSection_forget_essSurj σ lift
  exact {}

/-- Transport the braiding of the source along a monoidal equivalence. -/
@[instance_reducible] def braidingOfMonoidalEquivalence {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A]
    (F : A ⥤ B) [F.IsEquivalence] [m : F.Monoidal] : BraidedCategory B := by
  letI : F.asEquivalence.functor.Monoidal := m
  letI := F.asEquivalence.inverseMonoidal
  exact BraidedCategory.ofFullyFaithful F.asEquivalence.inverse

/-- A tensor-closed choice of central simples over the simple objects equips
the original category with a braiding. -/
@[instance_reducible] def braidingOfCenterSection
    (hunit : σ (fusionUnitClass ℂ) = fusionUnitClass ℂ)
    (closed : ∀ i j z, z ∉ Set.range σ →
      Module.finrank ℂ (z.rep ⟶ (σ i).rep ⊗ (σ j).rep) = 0) :
    BraidedCategory C := by
  let := centerSectionObjects_monoidal σ hunit closed
  let := centerSection_forget_isEquivalence σ lift
  exact braidingOfMonoidalEquivalence ((centerSectionObjects σ).ι ⋙ Center.forget C)

end CatLib.RankTwo
