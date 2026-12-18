/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:48:18 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Product
public import CatLib.CategoryTheory.Abelian.DelignePresentation

/-! # Exact factorization of finite tensor categories, Basak–Gelaki 3.11 -/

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

omit [IsAlgClosed k] in
/-- If all maps between two copies of the same object have the rank
predicted by the unit, its unit trace is the whole object. -/
theorem trivial_of_rank (Z : B)
    (r : Module.finrank k (Z ⟶ Z) =
      Module.finrank k (Z ⟶ 𝟙_ B) * Module.finrank k (𝟙_ B ⟶ Z)) :
    IsSumOfTensorUnits Z := by
  obtain ⟨T,m,n,p,hm,hp,lift⟩ := IsNormalTensorFunctor.exists_trace k (𝟙_ B) Z
  have t : IsSumOfTensorUnits T :=
    IsSumOfTensorUnits.quotient k (IsSumOfTensorUnits.sum fun _ => .unit) p
  have rank := (LinearEquiv.ofBijective (Linear.rightComp k (𝟙_ B) m)
    ⟨fun _ _ h => (cancel_mono m).mp h,lift⟩).finrank_eq
  have eq : Module.finrank k (Z ⟶ T) = Module.finrank k (Z ⟶ Z) := by
    obtain ⟨l,⟨e⟩⟩ := t
    rw [r,← rank,(Linear.homCongr k (Iso.refl Z) e).finrank_eq,
      (Linear.homCongr k (Iso.refl (𝟙_ B)) e).finrank_eq,
      (homBiproductLinearEquiv k _ _).finrank_eq,(homBiproductLinearEquiv k _ _).finrank_eq,
      Module.finrank_pi_fintype,Module.finrank_pi_fintype]
    simp [(IsSumOfTensorUnits.scalar (C := B) k).finrank_eq,mul_comm]
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Linear.rightComp k Z m) eq).mp (fun _ _ h => (cancel_mono m).mp h) (𝟙 Z)
  let := epi_of_epi_fac (show f ≫ m = 𝟙 Z from hf)
  exact t.quotient k m

variable (T : DeligneTensorProduct.{v,max (v+1) l} k A C B)
    (u : ∀ X Y, Nonempty (T.tensor.obj.obj (X,Y) ≅ i.obj X ⊗ j.obj Y))

include u

omit [IsAlgClosed k] in
theorem disjoint_of_product : Disjoint (k := k) i j := by
  rintro Z ⟨X,⟨e⟩⟩ ⟨Y,⟨f⟩⟩
  let a : T.tensor.obj.obj (X,𝟙_ C) ≅ Z := (u X _).some ≪≫
    tensorIso (Iso.refl _) (Functor.Monoidal.εIso j).symm ≪≫ ρ_ _ ≪≫ e
  let b : T.tensor.obj.obj (𝟙_ A,Y) ≅ Z := (u _ Y).some ≪≫
    tensorIso (Functor.Monoidal.εIso i).symm (Iso.refl _) ≪≫ λ_ _ ≪≫ f
  apply trivial_of_rank (k := k)
  rw [← (Linear.homCongr k a b).finrank_eq,← (T.exteriorHomEquiv _ _ _ _).finrank_eq,
    Module.finrank_tensorProduct,(Linear.homCongr k e.symm (Functor.Monoidal.εIso i)).finrank_eq,
    (Linear.homCongr k (Functor.Monoidal.εIso j) f.symm).finrank_eq,
    rank_map (k := k) i,rank_map (k := k) j]

omit [i.Full] [j.Full] [i.Additive] [IsTensorFunctor k i] [j.Additive] [IsTensorFunctor k j] in
/-- Exactness on exterior projectives follows by splitting successive
extensions after applying the action to a composition series. -/
theorem action_of_product : TwoSidedExact (k := k) i j := by
  intro P p Q q Z
  let L := tensorLeft (i.obj P)
  let R := tensorRight (j.obj Q)
  have base (S : B) [Simple S] : Projective (R.obj (L.obj S)) := by
    obtain ⟨X,Y,sx,sy,⟨e⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed A k) S
    let := projective_tensor_right P X
    let := projective_tensor_left Y Q
    let a : T.tensor.obj.obj (P ⊗ X,Y ⊗ Q) ≅ R.obj (L.obj S) :=
      (u _ _).some ≪≫
      tensorIso (Functor.Monoidal.μIso i P X).symm (Functor.Monoidal.μIso j Y Q).symm ≪≫
      (α_ _ _ _).symm ≪≫ tensorIso (α_ _ _ _) (Iso.refl _) ≪≫
      R.mapIso (L.mapIso ((u X Y).some.symm ≪≫ e))
    exact Projective.of_iso a (T.projective _ _)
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

theorem exact_of_product : Exact (k := k) i j := by
  refine ⟨disjoint_of_product T u,action_of_product T u,fun s => ?_⟩
  obtain ⟨X,Y,_,_,⟨e⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed A k) s.rep
  exact ⟨X,Y,_,(u X Y).some.hom,e.hom,inferInstance,inferInstance⟩

end FiniteFactorization
end CatLib

namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A C : Type*} {B : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

/-- Generation extends from simples to every object, with projective
factors and a quotient map. -/
theorem Exact.quotient (a : Exact (k := k) i j) (Z : B) :
    ∃ (P : A) (Q : C) (_ : Projective P) (_ : Projective Q) (p : i.obj P ⊗ j.obj Q ⟶ Z), Epi p := by
  obtain ⟨⟨X,Y⟩,p,ep⟩ := a.matching.product.exists_epi_from_exterior
    (LocallyFinite.finite_length (k := k) Z)
  exact a.exact.quotient ⟨X,Y,_,𝟙 _,p,inferInstance,ep⟩

/-- Theorem 3.11. The multiplication statement uses a bijection of
simple classes and the corresponding isomorphisms of cover objects. -/
theorem criterion :
    (Matching (k := k) i j ↔ Exact (k := k) i j) ∧
    (Exact (k := k) i j ↔ TwoSidedExact (k := k) i j ∧ Disjoint (k := k) i j ∧
      globalFPDim k B = globalFPDim k A * globalFPDim k C) := by
  refine ⟨⟨fun m => exact_of_product m.product (fun _ _ => ⟨Iso.refl _⟩),Exact.matching⟩,
    fun a => ⟨a.exact,a.disjoint,(dimension_criterion a.disjoint a.exact).2.mp a⟩,?_⟩
  exact fun ⟨h,d,e⟩ => (dimension_criterion d h).2.mpr e

end FiniteFactorization
end CatLib
