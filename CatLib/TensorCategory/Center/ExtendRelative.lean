/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:02:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ExtendSimple
public import CatLib.CategoryTheory.Abelian.SubquotientImageFinite
public import CatLib.TensorCategory.FullSubquotients
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Extending natural transformations from a tensor subcategory

For the relative-center proof of EGNO 7.17.6 one needs to extend
`X ⊗ F(−) ⟶ F(−) ⊗ V` to the whole ambient category when `X` is projective.
Choose a universal quotient of each projective cover in the image of
`F`. Projectivity lifts the prescribed maps along these quotients.
The presentation by simple classes then gives a natural transformation,
and the universal property of the quotients checks all its components.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]

namespace SimpleProjectiveCovers
variable [Abelian D] [Linear k D] [LocallyFinite k D]
    {E : Type*} [Category* E] [Abelian E] [Linear k E]
    (P : SimpleProjectiveCovers D) (split : IsSplit k D)
    (F : C ⥤ D) (L R : D ⥤ E) [L.Additive] [L.Linear k] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [R.Additive] [R.Linear k] [R.PreservesEpimorphisms]

include P split in
/-- Extending a transformation needs universal quotients only for the
simple projective covers. The source of the restriction functor may be
an arbitrary category, and the target of the transformation need not be finite. -/
theorem exists_extension_of_quotients
    (proj : ∀ i : SimpleClass D, Projective (L.obj i.rep))
    (quotients : ∀ i, ∃ (W : C) (q : P.obj i ⟶ F.obj W), Epi q ∧
      ∀ (T : C) (f : P.obj i ⟶ F.obj T), ∃ g : W ⟶ T, q ≫ F.map g = f)
    (a : F ⋙ L ⟶ F ⋙ R) :
    ∃ b : L ⟶ R, Functor.whiskerLeft F b = a := by
  choose W q epi factor using quotients
  let (i : SimpleClass D) : Epi (P.π i) := (P.isCover i).epi
  let j (i : SimpleClass D) := Projective.factorThru (𝟙 (L.obj i.rep)) (L.map (P.π i))
  have hj (i : SimpleClass D) : j i ≫ L.map (P.π i) = 𝟙 _ :=
    Projective.factorThru_comp _ _
  let v (i : SimpleClass D) := Projective.factorThru
    (j i ≫ L.map (q i) ≫ a.app (W i)) (R.map (q i))
  have hv (i : SimpleClass D) :
      v i ≫ R.map (q i) = j i ≫ L.map (q i) ≫ a.app (W i) :=
    Projective.factorThru_comp _ _
  obtain ⟨b, hb, _⟩ := P.existsUnique_natTrans k split L R j hj v
  refine ⟨b, NatTrans.ext (funext fun T => ?_)⟩
  let c (i : SimpleClass D) : (P.obj i ⟶ F.obj T) →ₗ[k] (L.obj i.rep ⟶ R.obj (F.obj T)) :=
    (Linear.leftComp k (R.obj (F.obj T)) (v i)).comp (R.mapLinearMap k)
  apply (P.existsUnique_desc k split L j hj c).unique
  · intro i f
    change j i ≫ L.map f ≫ b.app (F.obj T) = v i ≫ R.map f
    rw [b.naturality, ← Category.assoc, hb]
  · intro i f
    obtain ⟨g, hg⟩ := factor i T f
    change j i ≫ L.map f ≫ a.app T = v i ≫ R.map f
    have hn : L.map (F.map g) ≫ a.app T = a.app (W i) ≫ R.map (F.map g) := a.naturality g
    rw [← hg, L.map_comp, R.map_comp, Category.assoc, hn, ← Category.assoc (v i), hv]
    simp only [Category.assoc]

end SimpleProjectiveCovers

namespace RelativeEnd

variable [IsAlgClosed k] [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] [F.Full]

include k in
/-- The largest quotient of an ambient object in the image of a full
tensor functor, with its factorization stated in the source category. -/
theorem exists_image_quotient (X : D) :
    ∃ (W : C) (q : X ⟶ F.obj W), Epi q ∧
      ∀ (T : C) (f : X ⟶ F.obj T), ∃ g : W ⟶ T, q ≫ F.map g = f := by
  let : Epi (0 : X ⟶ F.obj 0) :=
    ⟨fun _ _ _ => (F.map_isZero (isZero_zero C)).eq_of_src _ _⟩
  obtain ⟨Q, p, hp, factor⟩ := exists_universal_quotient (subquotientImage F)
    (LocallyFinite.finite_length (k := k)) (Y := subquotientImage.obj F 0) (0 : X ⟶ F.obj 0)
  obtain ⟨W, ⟨e⟩⟩ := (IsTensorFunctor.subquotientImage_iff k F Q.obj).mp Q.property
  refine ⟨W, p ≫ e.inv, inferInstance, fun T f => ?_⟩
  obtain ⟨g, hg⟩ := factor (subquotientImage.obj F T) f
  refine ⟨F.preimage (e.hom ≫ g), ?_⟩
  rw [F.map_preimage, Category.assoc, Iso.inv_hom_id_assoc, hg]

include k in
/-- Every relative natural transformation on a full tensor subcategory
extends to the ambient category when the left tensor factor is projective. -/
theorem exists_extension (X V : D) [Projective X]
    (a : F ⋙ tensorLeft X ⟶ F ⋙ tensorRight V) :
    ∃ b : tensorLeft X ⟶ tensorRight V, Functor.whiskerLeft F b = a := by
  let := (tensorLeftAdjunction X (Xᘁ)).isRightAdjoint
  let := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
  let := (tensorRightAdjunction V (Vᘁ)).isLeftAdjoint
  let P := SimpleProjectiveCovers.choose k D
  exact P.exists_extension_of_quotients k (split_of_isAlgClosed D k) F
    (tensorLeft X) (tensorRight V) (fun i => projective_tensor_right X i.rep)
    (fun i => exists_image_quotient k F (P.obj i)) a

end RelativeEnd
end CatLib
