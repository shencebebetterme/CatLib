/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:54:50 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ProductCategory
public import CatLib.TensorCategory.Factorization.TranslateProjective

/-! # Projectives internal to the product category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]

local notation "O" => products k i j

theorem orbit_translate {Z : B} (z : Orbit (k := k) i j Z) (P : A) (Q : C) :
    Orbit (k := k) i j ((i.obj P ⊗ Z) ⊗ j.obj Q) := by
  obtain ⟨X,Y,f,hf⟩ := orbit_quotient k i j z
  have := MultiringCategory.epi_tensorHom k (𝟙 (i.obj P)) f
  have := MultiringCategory.epi_tensorHom k (𝟙 (i.obj P) ⊗ₘ f) (𝟙 (j.obj Q))
  exact ⟨_,_,_,𝟙 _,(pair_translate k i j P X Y Q).hom ≫ ((𝟙 (i.obj P) ⊗ₘ f) ⊗ₘ 𝟙 (j.obj Q)),
    inferInstance,by infer_instance⟩

/-- Stability of an ambient cover lets every map to an object in
the orbit descend to its target. -/
theorem descend_to_orbit {T Z : B} {q : T ⟶ Z} (hq : IsProjectiveCover q)
    (stable : ∀ (X : A) (Y : C),
      IsProjectiveCover ((tensorLeft (i.obj X) ⋙ tensorRight (j.obj Y)).map q))
    {W : B} (w : Orbit (k := k) i j W) (f : T ⟶ W) : ∃ g, q ≫ g = f := by
  obtain ⟨X,Y,p,hp⟩ := orbit_quotient k i j w
  have := hq.projective
  obtain ⟨b,hb⟩ := stable_pair_factor k i j q stable X Y (Projective.factorThru f p)
  exact ⟨b ≫ p,by rw [← Category.assoc,hb,Projective.factorThru_comp]⟩

private theorem translate_lift {T Z : B} {q : T ⟶ Z} (hq : IsProjectiveCover q)
    (stable : ∀ (X : A) (Y : C),
      IsProjectiveCover ((tensorLeft (i.obj X) ⋙ tensorRight (j.obj Y)).map q))
    (P : A) (Q : C) {X Y : B} (x : Orbit (k := k) i j X)
    (f : (i.obj P ⊗ Z) ⊗ j.obj Q ⟶ Y) (e : X ⟶ Y) [Epi e] :
    ∃ g, g ≫ e = f := by
  let := mapExactPairing i (ᘁP) P
  let := mapExactPairing j Q (Qᘁ)
  let adj := (tensorLeftAdjunction (i.obj (ᘁP)) (i.obj P)).comp
    (tensorRightAdjunction (j.obj Q) (j.obj (Qᘁ)))
  let R := tensorRight (j.obj (Qᘁ)) ⋙ tensorLeft (i.obj (ᘁP))
  have : Epi (R.map e) := by
    have := MultiringCategory.epi_tensorHom k e (𝟙 (j.obj (Qᘁ)))
    change Epi (i.obj (ᘁP) ◁ (e ▷ j.obj (Qᘁ)))
    simpa only [id_tensorHom,tensorHom_id] using MultiringCategory.epi_tensorHom k
      (𝟙 (i.obj (ᘁP))) (e ⊗ₘ 𝟙 (j.obj (Qᘁ)))
  have mem : Orbit (k := k) i j (R.obj X) := by
    obtain ⟨U,V,h⟩ := orbit_translate k i j x (ᘁP) (Qᘁ)
    exact ⟨U,V,IsSubquotientOf.trans ⟨_,(α_ _ _ _).inv,𝟙 _,inferInstance,inferInstance⟩ h⟩
  have := hq.projective
  have := hq.epi
  let u := adj.homEquiv Z Y f
  obtain ⟨h,hh⟩ := descend_to_orbit k i j hq stable mem (Projective.factorThru (q ≫ u) (R.map e))
  obtain ⟨g,rfl⟩ := (adj.homEquiv Z X).surjective h
  refine ⟨g,(adj.homEquiv Z Y).injective ?_⟩
  rw [adj.homEquiv_naturality_right]
  apply (cancel_epi q).mp
  rw [← Category.assoc,hh]
  exact Projective.factorThru_comp (q ≫ u) (R.map e)

/-- Every translate of an orbit object by projectives is projective
inside AC, irrespective of projectivity in B. -/
theorem internal_projective (Z : (O).FullSubcategory)
    (U : A) [Projective U] (V : C) [Projective V]
    (W : (O).FullSubcategory) (e : W.obj ≅ (i.obj U ⊗ Z.obj) ⊗ j.obj V) :
    Projective W := by
  obtain ⟨P,Q,T,q,a,b,hq,stable⟩ := stable_pair_cover k i j Z.obj
  obtain ⟨L,R,⟨r⟩⟩ := translate_retract k i j Z.obj a b U V
  let t := (Retract.ofIso e).trans r
  constructor
  intro X Y f p ep
  obtain ⟨g,hg⟩ := translate_lift k i j hq stable L R
    ((products_iff k i j _).mp X.property) (t.r ≫ (O).ι.map f) ((O).ι.map p)
  refine ⟨(O).homMk (t.i ≫ g),(O).ι.map_injective ?_⟩
  rw [Functor.map_comp]
  change (t.i ≫ g) ≫ _ = _
  rw [Category.assoc,hg,← Category.assoc,t.retract,Category.id_comp]

/-- The product subcategory is stable under the two-sided action. -/
def translate (Z : (O).FullSubcategory) (U : A) (V : C) : (O).FullSubcategory :=
  ⟨(i.obj U ⊗ Z.obj) ⊗ j.obj V,(products_iff k i j _).mpr
    (orbit_translate k i j ((products_iff k i j _).mp Z.property) U V)⟩

theorem translate_projective (Z : (O).FullSubcategory)
    (U : A) [Projective U] (V : C) [Projective V] :
    Projective (translate k i j Z U V) :=
  internal_projective k i j Z U V _ (Iso.refl _)

theorem pair_projective (U : A) [Projective U] (V : C) [Projective V] :
    Projective (pair k i j U V) := by
  let X := pair k i j (𝟙_ A) (𝟙_ C)
  let e : X.obj ≅ 𝟙_ B := tensorIso (Functor.Monoidal.εIso i).symm
    (Functor.Monoidal.εIso j).symm ≪≫ λ_ _
  exact internal_projective k i j X U V _
    (tensorIso ((ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm) (Iso.refl _))

end CatLib.FiniteFactorization
