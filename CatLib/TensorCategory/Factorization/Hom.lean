/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:36:05 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Dimension

/-! # Hom spaces for tensor subcategories meeting in sums of units -/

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

/-- Trivial intersection, including nonsimple objects. -/
def Disjoint (i : A ⥤ B) (j : C ⥤ B) : Prop :=
  ∀ X, i.essImage X → j.essImage X → IsSumOfTensorUnits X

omit [IsAlgClosed k] in
private theorem rank_lift {T Y : B} (m : T ⟶ Y) [Mono m] (X : B)
    (s : ∀ f : X ⟶ Y, ∃ g, g ≫ m = f) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (X ⟶ T) :=
  (LinearEquiv.ofBijective (Linear.rightComp k X m)
    ⟨fun _ _ h => (cancel_mono m).mp h,s⟩).finrank_eq.symm

theorem Disjoint.rank (d : Disjoint (k := k) i j) {X Y : B} (x : i.essImage X) (y : j.essImage Y) :
    Module.finrank k (X ⟶ Y) =
      Module.finrank k (X ⟶ 𝟙_ B) * Module.finrank k (𝟙_ B ⟶ Y) := by
  obtain ⟨T,m,n,p,hm,hp,lift⟩ := IsNormalTensorFunctor.exists_trace k (𝟙_ B) Y
  have t : IsSumOfTensorUnits T :=
    IsSumOfTensorUnits.quotient k (IsSumOfTensorUnits.sum fun _ => .unit) p
  have s (f : X ⟶ Y) : ∃ g, g ≫ m = f := by
    have a : i.essImage (image f) := (TensorFunctor.image_subcategory k i).subquotient
      ⟨X,𝟙 _,factorThruImage f,inferInstance,inferInstance⟩ x
    have b : j.essImage (image f) := (TensorFunctor.image_subcategory k j).subquotient
      ⟨image f,image.ι f,𝟙 _,inferInstance,inferInstance⟩ y
    obtain ⟨g,hg⟩ := (d _ a b).factor m lift (image.ι f)
    exact ⟨factorThruImage f ≫ g, by rw [Category.assoc,hg,image.fac]⟩
  obtain ⟨r,⟨e⟩⟩ := t
  rw [rank_lift (k := k) m X s,rank_lift (k := k) m _ lift,(Linear.homCongr k (Iso.refl X) e).finrank_eq,
    (Linear.homCongr k (Iso.refl (𝟙_ B)) e).finrank_eq,
    (homBiproductLinearEquiv k _ _).finrank_eq,(homBiproductLinearEquiv k _ _).finrank_eq,
    Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  simp [(IsSumOfTensorUnits.scalar (C := B) k).finrank_eq,mul_comm]

omit [IsAlgClosed k] in
theorem rank_map (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full] (X Y : A) :
    Module.finrank k (i.obj X ⟶ i.obj Y) = Module.finrank k (X ⟶ Y) :=
  (LinearEquiv.ofBijective (i.mapLinearMap k (X := X) (Y := Y))
    ⟨i.map_injective,i.map_surjective⟩).finrank_eq.symm

/-- The Hom dimensions multiply, even before imposing module exactness. -/
theorem Disjoint.rank_pair (d : Disjoint (k := k) i j) (X U : A) (Y V : C) :
    Module.finrank k (i.obj X ⊗ j.obj Y ⟶ i.obj U ⊗ j.obj V) =
      Module.finrank k (X ⟶ U) * Module.finrank k (Y ⟶ V) := by
  have a := TensorFunctor.image_subcategory k i
  have b := TensorFunctor.image_subcategory k j
  have x := a.tensor (a.dual (X := i.obj U) ⟨U,⟨Iso.refl _⟩⟩).2
    (Y := i.obj X) ⟨X,⟨Iso.refl _⟩⟩
  have y := b.tensor (X := j.obj V) ⟨V,⟨Iso.refl _⟩⟩
    (b.dual (X := j.obj Y) ⟨Y,⟨Iso.refl _⟩⟩).2
  rw [← (tensorLeftHomLinearEquiv k _ (i.obj U) ((i.obj U)ᘁ) _).finrank_eq,
    (Linear.homCongr k (α_ _ _ _).symm (Iso.refl _)).finrank_eq,
    (tensorRightHomLinearEquiv k _ (j.obj Y) ((j.obj Y)ᘁ) _).finrank_eq,
    d.rank x y,(tensorLeftHomLinearEquiv k _ (i.obj U) ((i.obj U)ᘁ) _).finrank_eq,
    (Linear.homCongr k (Iso.refl _) (ρ_ _)).finrank_eq,
    ← (tensorRightHomLinearEquiv k (𝟙_ B) (j.obj Y) ((j.obj Y)ᘁ) _).finrank_eq,
    (Linear.homCongr k (λ_ _) (Iso.refl _)).finrank_eq,rank_map (k := k) i,rank_map (k := k) j]

end FiniteFactorization
end CatLib
