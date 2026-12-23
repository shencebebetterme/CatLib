/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:58:12 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.InternalMatching
public import CatLib.TensorCategory.Factorization.Product
public import CatLib.CategoryTheory.Abelian.RightExactRestriction
public import CatLib.CategoryTheory.Abelian.DelignePresentation

/-! # Disjoint tensor subcategories multiply to their Deligne product -/

@[expose] public section
noncomputable section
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

variable {E : Type (u+1)} [Category.{u} E] [Abelian E] [Linear k E] [FiniteAbelianCategory k E]
    (T : DeligneTensorProduct.{u,u+1} k A C E)
open DeligneTensorProduct


local notation "O" => products k i j
set_option maxHeartbeats 1000000

/-- For disjoint tensor subcategories the entire product category AC
is a Deligne product, without an exactness or generation assumption on B.
The comparison identifies the functor on all exterior morphisms. -/
theorem Disjoint.internal_deligne (d : Disjoint (k := k) i j) :
    ∃ e : E ≌ (O).FullSubcategory, e.functor.Linear k ∧
      Nonempty ((T.tensor.obj ⋙ e.functor) ⋙ (O).ι ≅ (multiplication k i j).obj) := by
  let H := multiplication k i j
  let F := (T.lift H).obj
  let := TensorFunctor.limits k (F := i)
  let := TensorFunctor.limits k (F := j)
  have lim : PreservesFiniteLimits F := by
    refine (T.lift_exact H (fun Y => ?_) (fun X => ?_)).1
    · let t : Prod.sectL A Y ⋙ H.obj ≅ i ⋙ tensorRight (j.obj Y) :=
        NatIso.ofComponents (fun _ => Iso.refl _) (by
          intro X Z f
          change (i.map f ⊗ₘ j.map (𝟙 Y)) ≫ 𝟙 _ = 𝟙 _ ≫ i.map f ▷ j.obj Y
          simp)
      let := MultiringCategory.tensorRight_lex k (j.obj Y)
      exact preservesFiniteLimits_of_natIso t.symm
    · let t : Prod.sectR X C ⋙ H.obj ≅ j ⋙ tensorLeft (i.obj X) :=
        NatIso.ofComponents (fun _ => Iso.refl _) (by
          intro Y Z f
          change (i.map (𝟙 X) ⊗ₘ j.map f) ≫ 𝟙 _ = 𝟙 _ ≫ i.obj X ◁ j.map f
          simp)
      let := MultiringCategory.tensorLeft_lex k (i.obj X)
      exact preservesFiniteLimits_of_natIso t.symm
  let : PreservesFiniteColimits F := (T.lift H).property.1
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift H).property.1
  let : F.Linear k := (T.lift H).property.2
  let := finite_products k i j
  have mem (X : E) : (O) (F.obj X) := by
    obtain ⟨⟨U,V⟩,p,ep⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k:=k) X)
    let t : F.obj (T.tensor.obj.obj (U,V)) ≅ i.obj U ⊗ j.obj V := (T.liftIso H).app _
    exact (products_iff k i j _).mpr ⟨U,V,_,t.hom,F.map p,inferInstance,inferInstance⟩
  let G := (O).lift F mem
  have rex := rightExactLinear_of_fullyFaithful k (O).ι G F ((O).liftCompιIso F mem).symm
  let : PreservesFiniteColimits G := rex.1
  let : G.Linear k := rex.2
  let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ _ rex.1
  let : PreservesFiniteLimits (G ⋙ (O).ι) := preservesFiniteLimits_of_natIso
    ((O).liftCompιIso F mem).symm
  let := preservesFiniteLimits_of_reflects_of_preserves G (O).ι
  let R := SimpleProjectiveCovers.choose k E
  let D := SimpleProjectiveCovers.choose k (O).FullSubcategory
  let P := SimpleProjectiveCovers.choose k A
  let Q := SimpleProjectiveCovers.choose k C
  let cmp (X : A) (Y : C) : G.obj (T.tensor.obj.obj (X,Y)) ≅ pair k i j X Y :=
    (O).isoMk ((T.liftIso H).app (X,Y))
  have eqv : G.IsEquivalence := by
    refine R.equivalence_of_matching k D G (T.exteriorSimpleEquiv.symm.trans d.internal_labels) ?_ ?_
    · intro s
      obtain ⟨p,rfl⟩ := T.exteriorSimpleEquiv.surjective s
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      exact ⟨G.mapIso (T.exteriorSimpleRepIso p) ≪≫ cmp _ _ ≪≫ (d.internal_rep p).symm⟩
    intro s
    obtain ⟨p,rfl⟩ := T.exteriorSimpleEquiv.surjective s
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    have cover := (d.internal_cover (P.isCover p.1) (Q.isCover p.2)).post (d.internal_rep p).symm
    exact ⟨G.mapIso (T.exteriorProjectiveCoverIso P Q R p) ≪≫ cmp _ _ ≪≫
      (cover.nonempty_iso k (D.isCover (d.internal_labels p))).some⟩
  exact ⟨G.asEquivalence,inferInstanceAs (G.Linear k),
    ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T.tensor.obj ((O).liftCompιIso F mem) ≪≫
      T.liftIso H⟩⟩

end FiniteFactorization
end CatLib
