/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:36:38 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperTannakian
public import CatLib.FusionCategory.SuperWitt.DimensionTwo
public import CatLib.FusionCategory.Finiteness.RibbonDescent

/-! # Recognizing the fermionic center from ribbon data -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

set_option backward.isDefEq.respectTransparency false
/-- A two-label center with an invertible line of dimension one and twist
minus one has a fully faithful braided embedding of super vector spaces. -/
theorem slight_of_line {f : L} (ne : f ≠ u) (fp : fusionFPDim ℂ f.rep = 1)
    (dim : d f = 1) (tw : twistScalar ℂ r f = -1)
    (center : ∀ i : L, i ∈ Z ↔ i = u ∨ i = f) : IsSlightlyDegenerate ℂ C := by
  let A := centralizerClasses ℂ (⊤ : ObjectProperty C)
  have eq : A = Z := by rw [centralizer,property_top]
  have size : fusionGlobalFPDim (C := A.Category) ℂ = 2 := by
    change A.fpDim = 2
    have pair : Finset.univ.filter A.mem = {u,f} := by
      ext i
      rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,and_iff_right (Finset.mem_univ i)]
      rw [eq]
      exact center i
    rw [A.fpDim_eq_sum,pair,Finset.sum_pair ne.symm,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),
      fusionFPDim_unit,fp]
    norm_num
  let := SymmetricFusionCategory.ofExisting ℂ A.Category
  rcases tannakian_or_sVec_of_two ℂ (C := A.Category) size with tan | sup
  · have mem : f ∈ A := eq.symm ▸ (center f).mpr (.inr rfl)
    obtain ⟨i,e⟩ := A.simpleEquiv.surjective ⟨f,mem⟩
    have b : f.rep ≅ A.property.ι.obj i.rep :=
      eqToIso (congrArg SimpleClass.rep (congrArg Subtype.val e).symm) ≪≫ A.underlyingRepIso i
    have tr : drinfeldDimension ℂ f.rep = drinfeldDimension ℂ (A.property.ι.obj i.rep) :=
      quantumDimension_conjugate ℂ b _ _ (drinfeldIso_natural b.hom)
    rw [drinfeldDimension_map,← symmetricDimension_eq_drinfeldDimension,tan.positive i] at tr
    have dt := r.toBraidingTwist.pivotal_eq_mul_drinfeld (k := ℂ) f.rep _
      (twistScalar_smul_id ℂ r f).symm
    change d f = twistScalar ℂ r f * _ at dt
    rw [dim,tw,tr] at dt
    have bad := congrArg Complex.re dt
    simp at bad
    linarith [fusionFPDim_rep_pos ℂ i]
  let G := sup.some.symm
  let F := G.equiv.functor ⋙ A.property.ι
  have prop (W : C) : A.property W ↔ ∀ Y, Centralizes W Y := by
    rw [show A.property = _ from centralizerClasses_property ℂ (⊤ : ObjectProperty C)]
    exact ⟨fun h X => h X trivial,fun h X _ => h X⟩
  refine ⟨{ F := F
            ff := G.equiv.fullyFaithfulFunctor.comp A.property.fullyFaithfulι
            transparent := fun W => ?_ }⟩
  rw [← prop]
  constructor
  · rintro ⟨X,⟨a⟩⟩
    exact A.property.prop_of_iso a (G.equiv.functor.obj X).property
  intro h
  let X : A.Category := ⟨W,h⟩
  exact ⟨G.equiv.inverse.obj X,⟨A.property.ι.mapIso (G.equiv.counitIso.app X)⟩⟩
end CatLib.Transitive
