/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:41:12 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.DimensionMatching

/-! # Automatic two-sided exactness, Basak–Gelaki Question 3.12 -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]


set_option maxHeartbeats 900000
variable (m : Matching (k := k) i j)
include m

omit [i.Full] [j.Full] [IsAlgClosed k] [i.Additive] [IsTensorFunctor k i] [j.Additive]
  [IsTensorFunctor k j] in
/-- The product of covers of the two units is projective. By tensoring
it on the left and right and taking retracts we get all projective pairs. -/
theorem Matching.projective (P : A) (Q : C) [Projective P] [Projective Q] :
    Projective (i.obj P ⊗ j.obj Q) := by
  have := RingCategory.simpleUnit (C := A) k
  have := RingCategory.simpleUnit (C := C) k
  let a := SimpleClass.of (𝟙_ A)
  let b := SimpleClass.of (𝟙_ C)
  let U := SimpleProjectiveCovers.choose k A
  let V := SimpleProjectiveCovers.choose k C
  obtain ⟨e,t⟩ := m
  let := ((SimpleProjectiveCovers.choose k B).isCover (e (a,b))).projective
  have h : Projective (i.obj (U.obj a) ⊗ j.obj (V.obj b)) :=
    Projective.of_iso (t (a,b)).2.some inferInstance
  have := projective_tensor_left (i.obj P) (i.obj (U.obj a) ⊗ j.obj (V.obj b))
  have := projective_tensor_right (i.obj P ⊗ (i.obj (U.obj a) ⊗ j.obj (V.obj b))) (j.obj Q)
  have pr := Projective.of_iso (pair_translate k i j P (U.obj a) (V.obj b) Q).symm inferInstance
  have := (U.isCover a).epi
  have := (V.isCover b).epi
  let f := (𝟙 P ⊗ₘ U.π a) ≫ (𝟙 P ⊗ₘ (SimpleClass.repOfIso (𝟙_ A)).hom) ≫ (ρ_ P).hom
  let g := (V.π b ⊗ₘ 𝟙 Q) ≫ ((SimpleClass.repOfIso (𝟙_ C)).hom ⊗ₘ 𝟙 Q) ≫ (λ_ Q).hom
  have := MultiringCategory.epi_tensorHom k (𝟙 P) (U.π a)
  have := MultiringCategory.epi_tensorHom k (V.π b) (𝟙 Q)
  have : Epi f := by unfold f; infer_instance
  have : Epi g := by unfold g; infer_instance
  let r : Retract P (P ⊗ U.obj a) :=
    ⟨Projective.factorThru (𝟙 P) f,f,Projective.factorThru_comp ..⟩
  let s : Retract Q (V.obj b ⊗ Q) :=
    ⟨Projective.factorThru (𝟙 Q) g,g,Projective.factorThru_comp ..⟩
  let w := ((r.map i).map (tensorRight (j.obj Q))).trans
    ((s.map j).map (tensorLeft (i.obj (P ⊗ U.obj a))))
  exact @Retract.projective _ _ _ _ w pr

omit [i.Full] [j.Full] [IsAlgClosed k] [i.Additive] [IsTensorFunctor k i] [j.Additive]
  [IsTensorFunctor k j] in
theorem Matching.action : TwoSidedExact (k := k) i j := by
  intro P p Q q Z
  let L := tensorLeft (i.obj P)
  let R := tensorRight (j.obj Q)
  have base (S : B) [Simple S] : Projective (R.obj (L.obj S)) := by
    have hp := m.projective
    obtain ⟨e,t⟩ := m
    obtain ⟨⟨x,y⟩,eq⟩ := e.surjective (SimpleClass.of S)
    let a : i.obj x.rep ⊗ j.obj y.rep ≅ S :=
      (t (x,y)).1.some.symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫ SimpleClass.repOfIso S
    have := projective_tensor_right P x.rep
    have := projective_tensor_left y.rep Q
    exact Projective.of_iso (pair_translate k i j P x.rep y.rep Q ≪≫ R.mapIso (L.mapIso a)) (hp _ _)
  change Projective (R.obj (L.obj Z))
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) Z
  induction s with
  | zero z => exact (R.map_isZero (L.map_isZero z)).projective
  | snoc S ex simple _ ih =>
    let F := L ⋙ R
    have t : (S.map F).ShortExact := MultiringCategory.exact_right (k := k) _ _
      (MultiringCategory.exact_left (k := k) _ _ ex)
    let : Projective (S.map F).X₁ := ih
    let : Projective (S.map F).X₃ := base _
    exact Projective.of_iso t.splittingOfProjective.isoBinaryBiproduct.symm inferInstance


omit m in
/-- Basak–Gelaki Question 3.12, over an algebraically closed field of
arbitrary characteristic. Disjointness and the dimension identity suffice. -/
theorem Disjoint.automatic_exactness (d : Disjoint (k := k) i j)
    (eq : globalFPDim k B = globalFPDim k A * globalFPDim k C) : TwoSidedExact (k := k) i j :=
  (d.dimension_matching.2 eq).action

omit m in
/-- The dimension criterion with the action hypothesis removed. -/
theorem Disjoint.factorization_iff (d : Disjoint (k := k) i j) :
    Exact (k := k) i j ↔ globalFPDim k B = globalFPDim k A * globalFPDim k C :=
  ⟨fun h => (dimension_criterion d h.exact).2.mp h,
   fun eq => (dimension_criterion d (d.automatic_exactness eq)).2.mpr eq⟩

end FiniteFactorization
end CatLib
