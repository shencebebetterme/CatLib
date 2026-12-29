/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:00:21 +08:00
-/
module

public import CatLib.Modular.RestrictData
public import CatLib.FusionCategory.Deligne.ModelEquivalence
public import CatLib.FusionCategory.Dimension.MugerDecomposition
public import CatLib.FusionCategory.MugerModular

/-! # Gluing label-preserving lifts in a Müger decomposition

The Deligne product equivalence acts as prescribed on pure pairs. A
fusion-rule bijection must take a simple mixed product to the product of
the two image labels. Thus the equivalence reconstructed from two lifts
acts by the original permutation on every ambient simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses DeligneTensorProduct
open ClosedSimpleClasses.ExactFactorization
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
  subBraided productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {C D : Type 1} [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    {P R : ClosedSimpleClasses ℂ C} {Q U : ClosedSimpleClasses ℂ D}

/-- A simultaneous comparison of two exact factorizations with
mutually centralizing factors, including its action on mixed products. -/
theorem ClosedSimpleClasses.ExactFactorization.compare_on_pairs
    (x : P.ExactFactorization R) (y : Q.ExactFactorization U)
    (c : P ≤ R.centralizer) (d : Q ≤ U.centralizer)
    (F : LinearBraidedEquivalence ℂ P.Category Q.Category)
    (G : LinearBraidedEquivalence ℂ R.Category U.Category) :
    ∃ E : LinearBraidedEquivalence ℂ C D, ∀ (i : P.Category) (j : R.Category),
      Nonempty (E.equiv.functor.obj (i.obj ⊗ j.obj) ≅
        (F.equiv.functor.obj i).obj ⊗ (G.equiv.functor.obj j).obj) := by
  let A := ofFusion ℂ P.Category R.Category
  let B := ofFusion ℂ Q.Category U.Category
  let a := x.braidedEquivalence c
  let b := y.braidedEquivalence d
  let l : A.tensor.obj ⋙ a.equiv.functor ≅ (ExactFactorization.multiplication P R).obj :=
    A.liftIso _
  let r : B.tensor.obj ⋙ b.equiv.functor ≅ (ExactFactorization.multiplication Q U).obj :=
    B.liftIso _
  obtain ⟨H,⟨h⟩⟩ := braidedCongr_exterior (k := ℂ) F.equiv G.equiv
  refine ⟨(a.symm.trans H).trans b, fun i j => ⟨?_⟩⟩
  let v : a.equiv.inverse.obj (i.obj ⊗ j.obj) ≅ A.tensor.obj.obj (i,j) :=
    a.equiv.inverse.mapIso (l.app (i,j)).symm ≪≫ (a.equiv.unitIso.app _).symm
  exact b.equiv.functor.mapIso (H.equiv.functor.mapIso v ≪≫ h.app (i,j)) ≪≫
    r.app (F.equiv.functor.obj i,G.equiv.functor.obj j)

namespace ModularDataEquiv
variable {r : RibbonStructure C} {s : RibbonStructure D} (e : ModularDataEquiv ℂ r s)
    (hm : r.IsModular ℂ)

private theorem factor_iso (h : P = (e.rules hm).pull Q)
    (F : LinearBraidedEquivalence ℂ P.Category Q.Category)
    (w : SimpleClass.equivOfEquivalence F.equiv = (e.restrict hm P Q h).labels)
    (i : SimpleClass P.Category) :
    Nonempty ((F.equiv.functor.obj i.rep).obj ≅ (e.labels (P.simpleEquiv i).val).rep) := by
  rw [← e.restrict_labels hm P Q h,← w]
  exact ⟨Q.property.ι.mapIso (SimpleClass.mapRepIso F.equiv.functor i).symm ≪≫
    (Q.underlyingRepIso _).symm⟩

include hm in
omit [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] in
private theorem mixed_iso (E : LinearBraidedEquivalence ℂ C D)
    {i j l : SimpleClass C} (u : l.rep ≅ i.rep ⊗ j.rep)
    (v : E.equiv.functor.obj l.rep ≅ (e.labels i).rep ⊗ (e.labels j).rep) :
    Nonempty (E.equiv.functor.obj l.rep ≅ (e.labels l).rep) := by
  have n : 0 < fusionMultiplicity ℂ i.rep j.rep l.rep :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨u.hom,fun h => id_nonzero _ (by rw [← u.hom_inv_id,h,Limits.zero_comp])⟩
  rw [(e.rules hm).multiplicity] at n
  change 0 < fusionMultiplicity ℂ (e.labels i).rep (e.labels j).rep (e.labels l).rep at n
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp n
  let := Simple.of_iso (SimpleClass.mapRepIso E.equiv.functor l).symm
  let := Simple.of_iso v.symm
  let := isIso_of_hom_simple hf
  exact ⟨v ≪≫ (asIso f).symm⟩


/-- A criterion on the two restrictions with no primeness or cardinality
assumptions. The action on product labels is forced by the fusion rules. -/
theorem lifts_of_factorizations
    (x : P.ExactFactorization R) (y : Q.ExactFactorization U)
    (c : P ≤ R.centralizer) (d : Q ≤ U.centralizer)
    (p : P = (e.rules hm).pull Q) (q : R = (e.rules hm).pull U)
    (f : (e.restrict hm P Q p).Lifts) (g : (e.restrict hm R U q).Lifts) :
    e.Lifts := by
  obtain ⟨F,_,hf⟩ := f
  obtain ⟨G,_,hg⟩ := g
  obtain ⟨E,he⟩ := x.compare_on_pairs y c d F G
  apply e.lifts_of_iso E
  intro l
  let p' := (P.simpleEquiv.prodCongr R.simpleEquiv).trans x.labelEquiv
  obtain ⟨⟨i,j⟩,rfl⟩ := p'.surjective l
  let u := x.repIso (P.simpleEquiv i,R.simpleEquiv j)
  refine e.mixed_iso hm E u ?_
  exact E.equiv.functor.mapIso (u ≪≫ tensorIso (P.underlyingRepIso i) (R.underlyingRepIso j)) ≪≫
    (he i.rep j.rep).some ≪≫
      tensorIso (e.factor_iso hm p F hf i).some (e.factor_iso hm q G hg j).some

private theorem exact_centralizer (h : (P.restrictRibbon r).IsModular ℂ) :
    P.ExactFactorization P.centralizer := by
  have nd := (P.restrictRibbon r).isMugerNondegenerate_of_isModular ℂ h
  exact (exactFactorization_iff_dim _ _).mpr
    ⟨eq_unit_of_mem_centralizer nd,P.fpDim_mul_centralizer_of_nondegenerate nd⟩

/-- Lifts on the two sides of a Müger decomposition determine a lift
of the original marked data equivalence. -/
theorem lifts_of_centralizer (h : P = (e.rules hm).pull Q)
    (m : (P.restrictRibbon r).IsModular ℂ)
    (f : (e.restrict hm P Q h).Lifts)
    (g : (e.restrict hm P.centralizer Q.centralizer (e.centralizer_eq hm P Q h)).Lifts) :
    e.Lifts :=
  e.lifts_of_factorizations hm (exact_centralizer m)
    (exact_centralizer ((e.restrict hm P Q h).modular_iff.mp m))
    P.le_centralizer_centralizer Q.le_centralizer_centralizer h (e.centralizer_eq hm P Q h) f g

end ModularDataEquiv
end CatLib
