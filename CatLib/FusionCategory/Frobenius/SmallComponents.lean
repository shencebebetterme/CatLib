/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:02:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallBlock
public import CatLib.FusionCategory.Frobenius.SmallMass
public import CatLib.FusionCategory.Frobenius.InductionComponent
public import CatLib.FusionCategory.Frobenius.SmallSubcategoryIndex

/-! # Small component masses, double cosets and subcategory indices (v3, §10.6) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita LocalBlock
open TwoCategory TwoCategory.ModCat
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace Linking
open Local
variable (E : ClosedSimpleClasses ℂ C) (N : Modules C)
    [Fintype (SimpleClass N.carrier)] [Nonempty (SimpleClass N.carrier)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := N.carrier))
    {d : N.carrier → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (nd : mass d = fusionGlobalFPDim (C := C) ℂ)

include irr hd nd in
/-- Proposition 10.8 for an arbitrary family of induced component presentations.
Even repeated components are allowed. -/
theorem proposition10_8 {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (J : ι → N.carrier) [∀ i, Simple (J i)] {H : ι → C}
    (a : ∀ i, ModuleInternalHom C (J i) (J i) (H i))
    (R : ∀ i, Induction E N (J i) (H i))
    (small : ∑ i ∈ s, normalizedMass E N.semisimple d (J i) ≤ 4) :
    MassAgreement (∑ i ∈ s, (R i).link.tgt.componentMass E (J i) / E.categoricalDim)
      (∑ i ∈ s, normalizedMass E N.semisimple d (J i)) := by
  refine small_sum hs _ _ (fun i _ => normalizedMass_spectrum E hd irr N.semisimple nd (J i))
    (fun i _ h => ?_) small
  have fp := ((R i).corollary10_4 (a i) irr d hd nd).2.1
  have cat := ((R i).proposition10_3 (a i)).2.1
  rw [fp] at h
  rw [fp,cat]
  exact small_end (R i).F h

end Linking

namespace Local

/-- Proposition 10.8 on any indecomposable semisimple module category.
Choose the induced presentations once, before specifying the family of components. -/
theorem proposition10_8 {M : Type 1} [Category.{0} M] [Abelian M] [Linear ℂ M]
    [FiniteAbelianCategory ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] (E : ClosedSimpleClasses ℂ C)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) :
    let N := ModCat.of ℂ C M ss
    let H := fun i : SimpleClass M => ModuleInternalHom.fusionObject (C := C) ℂ i.rep i.rep
    ∃ R : ∀ i : SimpleClass M, Linking.Induction E N i.rep (H i),
      ∀ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d →
      mass d = fusionGlobalFPDim (C := C) ℂ →
      ∀ s : Finset (SimpleClass M), s.Nonempty →
      (∑ i ∈ s, normalizedMass E ss d i.rep) ≤ 4 →
      MassAgreement (∑ i ∈ s, (R i).link.tgt.componentMass E i.rep / E.categoricalDim)
        (∑ i ∈ s, normalizedMass E ss d i.rep) := by
  let N := ModCat.of ℂ C M ss
  let H := fun i : SimpleClass M => ModuleInternalHom.fusionObject (C := C) ℂ i.rep i.rep
  let R (i : SimpleClass M) : Linking.Induction E N i.rep (H i) :=
    (proposition10_3 E irr ss i.rep).choose
  refine ⟨R,fun d hd nd s hs small => ?_⟩
  let : Nonempty (SimpleClass M) := ⟨hs.choose⟩
  exact Linking.proposition10_8 E N irr hd nd s hs SimpleClass.rep
    (fun i => ModuleInternalHom.fusionWitness (C := C) ℂ i.rep i.rep) R small

variable (D E : ClosedSimpleClasses ℂ C)
local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))
attribute [local instance] regularLinearModuleCategory

theorem regular_normalized (X : C) [Simple X] :
    fpMass (component D X) / D.fpDim = normalizedMass D ss (fusionFPDim ℂ) X := by
  let := RestrictAction.action D.property.ι C
  let := restriction_linear (M := C) D
  let P := orbit D.Category X
  obtain ⟨fin, _, underlying⟩ := orbitStructure D.Category ss X
  let := SimpleClass.fintype ℂ P.FullSubcategory
  unfold component fpMass
  change _ = mass (fun K : P.FullSubcategory => fusionFPDim ℂ K.obj) / D.fpDim
  rw [sum_supported P underlying (fun e => fusionFPDim_iso ℂ e), Finset.sum_filter]

theorem regular_component_small (X : C) [Simple X] (small : fpMass (component D X) / D.fpDim ≤ 4) :
    ConjugateMass (categoricalMass (component D X) / D.categoricalDim)
      (fpMass (component D X) / D.fpDim) := by
  let : Nonempty I := ⟨SimpleClass.of X⟩
  obtain ⟨A,c,m,U,V,s,t,u,v,B,b,l,fin,T,ht,Y,F,sy,⟨e⟩,⟨a⟩⟩ := regular_generator D X
  obtain ⟨sf,h⟩ := component_factor_of_generator D B T ht X Y F e a
  let : B.functor.Additive := Functor.additive_of_preserves_binary_products _
  let H := X ⊗ (Xᘁ : C)
  let p := D.supportedPart H
  let q : SupportedPart T.property (B.functor.obj H) := {
    obj := B.functor.obj p.obj
    supported := (ht _).mpr p.supported
    ι := B.functor.map p.ι
    factors := by
      intro Z hz f
      let r := B.counitIso.app Z
      have hZ := (ht _).mp (T.isTensor.of_iso r.symm hz)
      refine ⟨r.inv ≫ B.functor.map (p.lift hZ (B.functor.preimage (r.hom ≫ f))), ?_⟩
      rw [Category.assoc, ← B.functor.map_comp, p.lift_ι, B.functor.map_preimage, Iso.inv_hom_id_assoc] }
  have map (R : C) : fusionFPDim ℂ (B.functor.obj R) = fusionFPDim ℂ R :=
    fusionFPDim_map ℂ B.functor (fun K L => (Functor.Monoidal.μIso B.functor K L).symm)
      (Functor.Monoidal.εIso B.functor).symm R
  let r := regular_hom_image B X
  let w : B.functor.obj p.obj ≅ homObj Y Y := q.congr (T.supportedPart _) r ≪≫ a.symm
  have eq : fpMass (component D X) / D.fpDim = fusionFPDim ℂ (homObj F F) := by
    rw [regular_normalized, (normalizedMass_formula D (regular_vector C) (regular_ind C) ss
      (fusionGlobalFPDim_numbering ℂ (Equiv.refl I)).symm X (ModuleInternalHom.regular X X)).1]
    change fusionFPDim ℂ H / fusionFPDim ℂ p.obj = _
    rw [← map H,← map p.obj,fusionFPDim_iso ℂ r,fusionFPDim_iso ℂ w,end_product Y F _ e,
      mul_div_cancel_left₀ _ (end_positive Y).ne']
  rw [eq] at small
  rw [h,eq]
  exact small_end F small

theorem stable_small {s : Finset I} (hs : s.Nonempty)
    (st : let := RestrictAction.action D.property.ι C
          IsActionStableSet D.Category (s : Set I))
    (small : fpMass s / D.fpDim ≤ 4) :
    MassAgreement (categoricalMass s / D.categoricalDim) (fpMass s / D.fpDim) := by
  let : Nonempty I := ⟨fusionUnitClass ℂ⟩
  obtain ⟨t,J,ht,e⟩ := stable_partition D
    (fun i => (squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i),fusionFPDim ℂ i.rep ^ 2)) hs st
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [Prod.fst_sum,Prod.snd_sum] at a b
  rw [fpMass,b,Finset.sum_div] at small
  rw [categoricalMass,fpMass,a,b,Finset.sum_div,Finset.sum_div]
  refine small_sum ht _ _ (fun i _ => ?_) (fun i _ => regular_component_small D (J i).rep) small
  rw [← fpMass,regular_normalized]
  exact normalizedMass_spectrum D (regular_vector C) (regular_ind C) ss
    (fusionGlobalFPDim_numbering ℂ (Equiv.refl I)).symm _

theorem proposition10_8_doubleCoset (X : C) [Simple X] (H : ClosedSimpleClasses ℂ C)
    (h : H = D ∨ H = E) (small : fpMass (doubleCoset D E X) / H.fpDim ≤ 4) :
    MassAgreement (categoricalMass (doubleCoset D E X) / H.categoricalDim)
      (fpMass (doubleCoset D E X) / H.fpDim) := by
  rcases h with rfl | rfl
  · exact stable_small H (doubleCoset_nonempty H E X) (doubleCoset_stable H E X) small
  let := simple_rightDual ℂ X
  rw [doubleCoset_dual_mass] at small
  rw [doubleCoset_dual_categoricalMass,doubleCoset_dual_mass]
  exact stable_small H (doubleCoset_nonempty H D _) (doubleCoset_stable H D _) small

/-- The categorical index in Corollary 10.9. Removing the unit coset
subtracts one in both normalizations and leaves a mass at most four. -/
theorem corollary10_9_categorical (small : E.fpIndex ≤ 5) :
    ConjugateMass ((⊤ : ClosedSimpleClasses ℂ C).categoricalDim / E.categoricalDim) E.fpIndex := by
  have nz : E.categoricalDim ≠ 0 := by
    let := SimpleClass.fintype ℂ E.Category
    rw [E.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact categoricalDimOfIso_ne_zero ℂ _
  by_cases proper : E = ⊤
  · refine ⟨AlgEquiv.refl,?_⟩
    rw [E.fpIndex_eq_one_iff.mpr proper,← proper,div_self nz,Complex.ofReal_one,map_one]
  let s := Finset.univ.filter fun i : I => ¬ E.mem i
  have ne : s.Nonempty := by
    by_contra h
    apply proper
    apply top_unique
    intro i _
    exact by_contra fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have st : let := RestrictAction.action E.property.ι C
            IsActionStableSet E.Category (s : Set I) := by
    intro act i j hi ij
    let := restriction_linear (M := C) E
    have ex : IsExactModuleAction E.Category C := fun _ _ _ => FusionCategory.projective ℂ _
    obtain ⟨U, Z, f, p, mf, ep⟩ := ij.symm ℂ ex
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj => (Finset.mem_filter.mp hi).2 ?_⟩
    have sub : E.property (U.obj ⊗ j.rep) :=
      ObjectProperty.prop_tensor U.property ((E.simple_rep j).mpr hj)
    exact (E.simple_rep i).mp (E.property.prop_of_epi p (E.property.prop_of_mono f sub))
  have mass : E.fpDim + fpMass s = fusionGlobalFPDim (C := C) ℂ := by
    rw [E.fpDim_eq_sum, fusionGlobalFPDim_numbering ℂ (Equiv.refl I)]
    exact Finset.sum_filter_add_sum_filter_not _ E.mem (fun i => fusionFPDim ℂ i.rep ^ 2)
  have cat : E.categoricalDim + categoricalMass s = (⊤ : ClosedSimpleClasses ℂ C).categoricalDim := by
    have all : Finset.univ.filter (⊤ : ClosedSimpleClasses ℂ C).mem = Finset.univ := by
      ext i
      simp
      trivial
    rw [← categoricalMass_subcategory E,← categoricalMass_subcategory,all]
    exact Finset.sum_filter_add_sum_filter_not _ E.mem (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i))
  rw [ClosedSimpleClasses.fpIndex,← mass,add_div,div_self E.fpDim_pos.ne'] at small ⊢
  obtain ⟨σ,h⟩ := (stable_small E ne st (by linarith)).conjugate
  exact ⟨σ,by rw [← cat,add_div,div_self nz,map_add,map_one,h,Complex.ofReal_add,Complex.ofReal_one]⟩

end Local
end CatLib.Frobenius
