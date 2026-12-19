/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:14:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleImageFree
public import CatLib.TensorCategory.Factorization.Regular
public import CatLib.TensorCategory.Module.SimpleAlgebraDual
public import CatLib.CategoryTheory.Abelian.DeligneRecognition

/-! # Deligne products of a factor with modules over the other factor -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open RightModules FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped MonoidalLeftAction CategoryTheory.Prod TensorProduct
set_option maxRecDepth 4000
set_option maxHeartbeats 950000
universe u v l
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A C : Type*} {B : Type (u+1)}
    [Category.{u} A] [Category.{u} C] [Category.{u} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    (i : A ⥤ B) [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Monoidal] [j.Additive] [IsTensorFunctor k j] (R : Mon C)

local notation "M" => RightModules R.X
local notation "S" => j.mapMon.obj R
set_option quotPrecheck false
local notation "W" => RightModules (S).X
local notation "I" => laxImage j R

/-- The universal arrow from the generator of a free module gives a
linear equivalence on Hom spaces. -/
def freeHom (X : C) (Y : M) :
    ((rightModuleMonad R.X).free.obj X ⟶ Y) ≃ₗ[k] (X ⟶ Y.A) :=
  LinearEquiv.ofBijective
    ((Linear.leftComp k Y.A ((rightModuleMonad R.X).η.app X)).comp
      ((rightModuleMonad R.X).forget.mapLinearMap k))
    (by
      convert ((freeAdjunction R.X).homEquiv X Y).bijective using 1 <;> try rfl
      funext f
      rw [Adjunction.homEquiv_unit]
      change (rightModuleMonad R.X).η.app X ≫ f.f = (_ ≫ 𝟙 _) ≫ f.f
      rw [Category.comp_id])

theorem image_exact : PreservesFiniteLimits (I) ∧ PreservesFiniteColimits (I) := by
  let := TensorFunctor.limits (F := j) k
  let := TensorFunctor.colimits (F := j) k
  let U := (rightModuleMonad (S).X).forget
  let : PreservesFiniteLimits ((I) ⋙ U) :=
    inferInstanceAs (PreservesFiniteLimits ((rightModuleMonad R.X).forget ⋙ j))
  let : PreservesFiniteColimits ((I) ⋙ U) :=
    inferInstanceAs (PreservesFiniteColimits ((rightModuleMonad R.X).forget ⋙ j))
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves (I) U,
    preservesFiniteColimits_of_reflects_of_preserves (I) U⟩

/-- Ordered multiplication of the first factor by the image of a right
module from the second factor. -/
def modulePairing : RightExactBilinearFunctor k A M W := by
  let : (I).Linear k := ⟨fun {X Y} f r => Monad.Algebra.Hom.ext (j.map_smul r f.f)⟩
  let := (image_exact j R).2
  let := TensorFunctor.colimits (F := i) k
  let J := (i.prod (I)) ⋙ Functor.uncurry.obj (curriedAction B (W))
  refine ⟨J,?_,?_⟩
  · intro x
    have h : Prod.sectL A x ⋙ J = i ⋙ actionRight B ((I).obj x) := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro X Y f
      change i.map f ⊵ₗ (I).obj x ≫ i.obj Y ⊴ₗ (I).map (𝟙 x) = 𝟙 _ ≫ _ ≫ 𝟙 _
      simp
    rw [h]
    exact ⟨inferInstanceAs (PreservesFiniteColimits (i ⋙ actionRight B ((I).obj x))),inferInstance⟩
  · intro X
    have h : Prod.sectR X (M) ⋙ J = (I) ⋙ actionLeft (W) (i.obj X) := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro x y f
      change i.map (𝟙 X) ⊵ₗ (I).obj x ≫ i.obj X ⊴ₗ (I).map f = 𝟙 _ ≫ _ ≫ 𝟙 _
      simp
    rw [h]
    exact ⟨inferInstanceAs (PreservesFiniteColimits ((I) ⋙ actionLeft (W) (i.obj X))),inferInstance⟩

local notation "F" => (rightModuleMonad R.X).free
local notation "J" => modulePairing i j R

theorem modulePairing_map {P Q : A} {x y : M} (f : P ⟶ Q) (g : x ⟶ y) :
    ((J).obj.map (f ×ₘ g)).f = i.map f ⊗ₘ j.map g.f := by
  change (i.map f ⊗ₘ 𝟙 (j.obj x.A)) ≫ (𝟙 (i.obj Q) ⊗ₘ j.map g.f) = _
  simp [MonoidalCategory.tensorHom_def]

def exteriorHom (P : A) (Y : C) :
    ((J).obj.obj (P,(F).obj Y) ⟶ (J).obj.obj (P,(F).obj Y)) ≃ₗ[k]
      (i.obj P ⊗ j.obj Y ⟶ i.obj P ⊗ j.obj (Y ⊗ R.X)) :=
  (Linear.homCongr k (exteriorFree j R (i.obj P) Y).symm
    (Iso.refl ((J).obj.obj (P,(F).obj Y)))).trans
      (freeHom (k := k) (S) _ ((J).obj.obj (P,(F).obj Y)))

theorem exteriorHom_pair {P : A} {Y : C} (f : P ⟶ P) (g : (F).obj Y ⟶ (F).obj Y) :
    exteriorHom i j R P Y ((J).obj.map (f ×ₘ g)) =
      i.map f ⊗ₘ j.map (freeHom (k := k) R Y _ g) := by
  change (rightModuleMonad (S).X).η.app _ ≫ ((exteriorFree j R (i.obj P) Y).hom.f ≫
      ((J).obj.map (f ×ₘ g)).f) ≫ 𝟙 _ =
    i.map f ⊗ₘ j.map ((rightModuleMonad R.X).η.app Y ≫ g.f)
  erw [Category.comp_id,← Category.assoc,exteriorFree_unit,modulePairing_map,
    ← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp]
  rw [j.map_comp]

variable [IsAlgClosed k] [i.Full] [j.Full] (h : Exact (k := k) i j)
include h in
theorem modulePairing_bijective (P : A) (Y : C) :
    Function.Bijective ((J).mapTensor P P ((F).obj Y) ((F).obj Y)) := by
  let L := (TensorProduct.congr (LinearEquiv.refl k (P ⟶ P))
    (freeHom (k := k) R Y ((F).obj Y))).trans
    (h.matching.product.exteriorHomEquiv P P Y (Y ⊗ R.X))
  have t : (exteriorHom i j R P Y).toLinearMap.comp
      ((J).mapTensor P P ((F).obj Y) ((F).obj Y)) = L.toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    change exteriorHom i j R P Y ((J).mapTensor P P ((F).obj Y) ((F).obj Y) (f ⊗ₜ[k] g)) =
      L (f ⊗ₜ[k] g)
    unfold L
    rw [RightExactBilinearFunctor.mapTensor_tmul,exteriorHom_pair,LinearEquiv.trans_apply,
      TensorProduct.congr_tmul]
    erw [DeligneTensorProduct.exteriorHomEquiv_tmul]
    rfl
  exact (Function.Bijective.of_comp_iff' (exteriorHom i j R P Y).bijective _).mp
    (show Function.Bijective ((exteriorHom i j R P Y).toLinearMap.comp
      ((J).mapTensor P P ((F).obj Y) ((F).obj Y))) by rw [t]; exact L.bijective)

/-- An exact factorization B = A • C induces a Deligne product
B_{jR} = A ⊠ C_R for every algebra R in C. -/
def Exact.moduleProduct (h : Exact (k := k) i j) :
    DeligneTensorProduct.{u,u+1} k A (M) (W) where
  tensor := J
  universal Z _ _ _ := by
    let := RightModules.finiteAbelian_of_preservesFiniteColimits k R.X
    let := RightModules.finiteAbelian_of_preservesFiniteColimits k (S).X
    obtain ⟨P,hp,p⟩ := FiniteAbelianCategory.exists_projective_separator (C := A) k
    obtain ⟨Y,hy,y⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
    let := (freeAdjunction R.X).map_projective Y hy
    let e := exteriorFree j R (i.obj P) Y
    have r := h.matching.product.isSeparator P Y p y
    have s := r.leftAdjoint_obj (freeAdjunction (S).X)
    have z : IsSeparator ((J).obj.obj (P,(F).obj Y)) := by
      apply (Preadditive.isSeparator_iff _).mpr
      intro X Y' f hf
      apply (Preadditive.isSeparator_iff _).mp s
      intro a
      exact (cancel_epi e.inv).mp (by rw [← Category.assoc,hf,comp_zero])
    let t := h.matching.product.projective P Y
    let : Projective ((J).obj.obj (P,(F).obj Y)) :=
      Projective.of_iso e ((freeAdjunction (S).X).map_projective _ t)
    exact DeligneTensorProduct.universal_of_projective_generators (J) P ((F).obj Y) p
      (y.leftAdjoint_obj (freeAdjunction R.X)) z (modulePairing_bijective i j R h P Y) Z

end CatLib.FiniteFactorization
