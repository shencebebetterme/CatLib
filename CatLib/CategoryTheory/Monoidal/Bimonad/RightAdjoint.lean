/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:32:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.FreeCoaction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Hopf

/-! # A right adjoint to a Hopf monad -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

open Category
noncomputable section

theorem leftOperator_natural {M N : T.Algebra} (f : M ⟶ N) (X : C) :
    T.free.map (X ◁ f.f) ≫ leftOperator X N =
      leftOperator X M ≫ T.free.obj X ◁ f := by
  apply free_ext
  rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,← assoc,unit_free_map,assoc,
    leftOperator_unit,← assoc,leftOperator_unit]
  exact whisker_exchange (T.η.app X) f.f

variable [RightRigidCategory C] [RigidCategory T.Algebra]

def rightAdjointEquiv (X Y : C) :
    (T.obj X ⟶ Y) ≃ (X ⟶ (ᘁ(T.free.obj (Yᘁ))).A) :=
  let _ := leftOperator_iso (Yᘁ) (T.free.obj X)
  (Iso.homCongr (Iso.refl _) (ρ_ Y).symm).trans <|
    (tensorLeftHomEquiv _ Y (Yᘁ) _).symm.trans <|
      (freeEquiv _ (𝟙_ T.Algebra)).symm.trans <|
        (asIso (leftOperator (Yᘁ) (T.free.obj X))).homFromEquiv.trans <|
          (tensorLeftHomEquiv _ _ (T.free.obj (Yᘁ)) _).trans <|
            (Iso.homCongr (Iso.refl _) (ρ_ _)).trans <|
              freeEquiv X _

theorem rightAdjointEquiv_natural {X Z Y : C} (f : X ⟶ Z) (g : T.obj Z ⟶ Y) :
    rightAdjointEquiv X Y (T.map f ≫ g) = f ≫ rightAdjointEquiv Z Y g := by
  have h {A B : C} {M : T.Algebra} (u : A ⟶ B) (v : T.free.obj B ⟶ M) :
      freeEquiv A M (T.free.map u ≫ v) = u ≫ freeEquiv B M v := by
    change T.η.app A ≫ T.map u ≫ v.f = _
    exact (T.unit_naturality_assoc C u v.f).symm
  have k {A B : C} {M : T.Algebra} (u : A ⟶ B) (v : B ⟶ M.A) :
      (freeEquiv A M).symm (u ≫ v) = T.free.map u ≫ (freeEquiv B M).symm v := by
    apply (freeEquiv A M).injective
    rw [h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have w : IsIso (leftOperator (Yᘁ) (T.free.obj X)) := leftOperator_iso _ _
  have t : IsIso (leftOperator (Yᘁ) (T.free.obj Z)) := leftOperator_iso _ _
  have eq : inv (leftOperator (Yᘁ) (T.free.obj X)) ≫ T.free.map ((Yᘁ : C) ◁ T.map f) =
      T.free.obj (Yᘁ) ◁ T.free.map f ≫ inv (leftOperator (Yᘁ) (T.free.obj Z)) := by
    apply (cancel_epi (leftOperator (Yᘁ) (T.free.obj X))).mp
    erw [IsIso.hom_inv_id_assoc,← assoc,← leftOperator_natural (T.free.map f),
      assoc,IsIso.hom_inv_id,comp_id]
    rfl
  simp only [rightAdjointEquiv,Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_inv,
    Iso.symm_hom,Iso.homFromEquiv,Equiv.coe_fn_mk,asIso_inv,id_comp,assoc]
  erw [tensorLeftHomEquiv_symm_naturality,k,← assoc (inv _),eq,assoc (T.free.obj (Yᘁ) ◁ T.free.map f),← h]
  congr 1
  rw [← assoc (T.free.map f)]
  congr 1
  apply (tensorLeftHomEquiv _ _ (T.free.obj (Yᘁ)) _).symm.injective
  rw [Equiv.symm_apply_apply,tensorLeftHomEquiv_symm_naturality (T.free.map f),Equiv.symm_apply_apply]
  rfl

def adjointData (T : Monad C) [IsBimonad T] [RigidCategory T.Algebra] :
    Σ R, T.toFunctor ⊣ R :=
  let e := fun X Y => rightAdjointEquiv (T := T) X Y
  let n := fun (X Z Y : C) (f : X ⟶ Z) (g : T.obj Z ⟶ Y) => rightAdjointEquiv_natural (T := T) f g
  ⟨Adjunction.rightAdjointOfEquiv (F := T.toFunctor) e n,
    Adjunction.adjunctionOfEquivRight e n⟩

end
end CatLib.Bimonad
