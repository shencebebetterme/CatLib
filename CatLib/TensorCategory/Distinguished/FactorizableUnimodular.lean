/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:59:33 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.BraidedRadford
public import CatLib.TensorCategory.Center.Factorizable
public import CatLib.CategoryTheory.Linear.FiniteCopowerFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Unimodularity of factorizable finite tensor categories (EGNO 8.10.10) -/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C]
  [FiniteTensorCategory k C] [BraidedCategory C] {P : Type*} [Category* P]
  [Abelian P] [Linear k P] (T : DeligneTensorProduct.{v,max u v} k C C P)

private def projectiveProbe (A B : C) [Projective A] [Projective B] :
    RightExactBilinearFunctor k C C (Center C) := by
  let V := DeligneTensorProduct.homTensor k A B
  let _ (p : C × C) : Module.Finite k (V.obj.obj p) :=
    inferInstanceAs (Module.Finite k ((A ⟶ p.1) ⊗[k] (B ⟶ p.2)))
  refine ⟨FiniteCopower.ofFunctor k V.obj (𝟙_ (Center C)), ?_, ?_⟩
  · intro Y
    let F := Prod.sectL C Y ⋙ V.obj
    let (X : C) : Module.Finite k (F.obj X) := inferInstanceAs (Module.Finite k (V.obj.obj (X,Y)))
    let : PreservesFiniteColimits F := (V.property.1 _).1
    let : F.Linear k := (V.property.1 _).2
    exact ⟨inferInstanceAs (PreservesFiniteColimits (FiniteCopower.ofFunctor k F (𝟙_ (Center C)))),
      inferInstanceAs ((FiniteCopower.ofFunctor k F (𝟙_ (Center C))).Linear k)⟩
  · intro X
    let F := Prod.sectR X C ⋙ V.obj
    let (Y : C) : Module.Finite k (F.obj Y) := inferInstanceAs (Module.Finite k (V.obj.obj (X,Y)))
    let : PreservesFiniteColimits F := (V.property.2 _).1
    let : F.Linear k := (V.property.2 _).2
    exact ⟨inferInstanceAs (PreservesFiniteColimits (FiniteCopower.ofFunctor k F (𝟙_ (Center C)))),
      inferInstanceAs ((FiniteCopower.ofFunctor k F (𝟙_ (Center C))).Linear k)⟩

omit [BraidedCategory C] in
/-- In the exterior product, distinct simple objects cannot be exchanged
between the two factors. Test the claimed isomorphism against the tensor
product of the representables of their projective covers. -/
theorem simple_iso_of_exterior_swap (X Y : C) [Simple X] [Simple Y]
    (i : T.tensor.obj.obj (X,Y) ≅ T.tensor.obj.obj (Y,X)) : Nonempty (X ≅ Y) := by
  by_contra! hn
  obtain ⟨A, p, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) X
  obtain ⟨B, q, hq⟩ := FiniteAbelianCategory.exists_cover (k := k) Y
  let := hp.projective
  let := hq.projective
  let W := projectiveProbe k C A B
  let e := ((T.liftIso W).app (X,Y)).symm ≪≫ (T.lift W).obj.mapIso i ≪≫ (T.liftIso W).app (Y,X)
  have U : ¬ IsZero (𝟙_ (Center C)) := by
    let := RingCategory.simpleUnit (C := C) k
    intro z
    exact Simple.not_isZero (𝟙_ C) ((Center.forget C).map_isZero z)
  have zero : IsZero (W.obj.obj (Y,X)) := by
    apply (FiniteCopower.isZero_iff_finrank_eq_zero k (𝟙_ (Center C))
      ((A ⟶ Y) ⊗[k] (B ⟶ X)) U).mpr
    have : Subsingleton (X ⟶ Y) := by
      apply subsingleton_of_forall_eq (0 : X ⟶ Y)
      intro f
      by_contra ne
      have := isIso_of_hom_simple ne
      exact hn.false (asIso f)
    rw [Module.finrank_tensorProduct, ← (hp.homToSimpleEquiv k Y).finrank_eq,
      Module.finrank_zero_of_subsingleton, zero_mul]
  have hz := (FiniteCopower.isZero_iff_finrank_eq_zero k (𝟙_ (Center C))
    ((A ⟶ X) ⊗[k] (B ⟶ Y)) U).mp (zero.of_iso e)
  rw [Module.finrank_tensorProduct, ← (hp.homToSimpleEquiv k X).finrank_eq,
    ← (hq.homToSimpleEquiv k Y).finrank_eq] at hz
  exact (Nat.mul_pos (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨𝟙 X, id_nonzero X⟩)
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨𝟙 Y, id_nonzero Y⟩)).ne' hz

/-- In a factorizable finite tensor category, every transparent simple
object represents the tensor unit. -/
theorem simple_iso_unit_of_factorizable (factor : IsFactorizable k C T)
    (X : C) [Simple X] (central : ∀ V, Centralizes X V) : Nonempty (X ≅ 𝟙_ C) := by
  let := RingCategory.simpleUnit (C := C) k
  let : (centerLift k C T).IsEquivalence := factor
  let f : (Center.ofBraided C).obj X ⟶ (reverseBraided (A := C)).obj X :=
    ⟨𝟙 X, fun V => by
      change 𝟙 X ▷ V ≫ (β_ V X).inv = (β_ X V).hom ≫ V ◁ 𝟙 X
      rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      exact ((centralizes_iff_braiding X V).mp (central V)).symm⟩
  let : IsIso f.f := inferInstanceAs (IsIso (𝟙 X))
  apply simple_iso_of_exterior_swap k C T
  exact (centerLift k C T).preimageIso ((centerLiftPositive k C T).app X ≪≫
    Center.isoMk f ≪≫ ((centerLiftNegative k C T).app X).symm)

/-- EGNO 8.10.10. The distinguished object of a factorizable braided
finite tensor category is the tensor unit. -/
theorem isUnimodular_of_isFactorizable (factor : IsFactorizable k C T) :
    IsUnimodularCategory C := by
  obtain ⟨D, hD⟩ := exists_distinguishedObject k C
  let := hD.1
  obtain ⟨i⟩ := simple_iso_unit_of_factorizable k C T factor D (Radford.distinguished_centralizes k hD)
  obtain ⟨s, A, p, q, hp, hq⟩ := hD
  let := hq.projective
  let := hq.epi
  let := RingCategory.simpleUnit (C := C) k
  exact ⟨inferInstance, A, p, q ≫ i.hom, hp, isProjectiveCover_of_indecomposable k (hq.indecomposable k) _⟩

end CatLib.FusionCenter
