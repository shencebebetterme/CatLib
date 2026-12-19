/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:10:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionCoefficients
public import CatLib.TensorCategory.RelativeSequence.Converse

/-! # Surjectivity from transitivity of the action -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

def translateIso (X : B) (L : A) :
    ((action B T).obj (X ⊗ i.obj L)).obj ≅ actionLeft M L ⋙ ((action B T).obj X).obj := by
  let := RestrictAction.right i B
  let R := (pairing i T lin).obj
  let u : (Prod.sectR (X ⊙ᵣ L) M ⋙ R.toFunctor) ≅
      actionLeft M L ⋙ Prod.sectR X M ⋙ R.toFunctor :=
    NatIso.ofComponents (R.balance X L) (by
      intro m n f
      have h := R.naturality (𝟙 X) (𝟙 L) f
      simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id,
        id_actionHom] at h
      exact h)
  exact NatIso.ofComponents (R.balance X L) (by
    intro m n f
    have h := u.hom.naturality f
    change (𝟙 (X ⊗ i.obj L) ⊙ₗₘ (slice T).map f) ≫ (R.balance X L n).hom =
      (R.balance X L m).hom ≫ (𝟙 X ⊙ₗₘ (slice T).map (L ⊴ₗ f)) at h
    rw [id_actionHom (X ⊗ i.obj L),id_actionHom X] at h
    exact h)

omit [i.Additive] [IsTensorFunctor k i] [i.Monoidal] in
/-- Surjectivity on the functor category follows from generation by translates
in each of the two module categories. -/
theorem surjective_of_translates
    (tr : ∀ X L, Nonempty (((action B T).obj (X ⊗ i.obj L)).obj ≅
      actionLeft M L ⋙ ((action B T).obj X).obj))
    (ta : TransitiveAction A M) (tb : TransitiveAction B N)
    (nz : ∃ m : M, ¬ IsZero m) : Surjective B T := by
  intro G
  obtain ⟨m,hm⟩ := nz
  obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple hm
  obtain ⟨P,hP,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let S := s.rep
  have gen := (ModuleInternalHom.generator_iff_composition_factors k (ModuleWeight.exact k tb)
    ((slice T).obj S)).mpr (fun j => tb _ (slice_nonzero (Simple.not_isZero _)) j.rep)
  obtain ⟨X,p,ep⟩ := gen (G.obj.obj P)
  let F := (action B T).obj X
  let : PreservesFiniteColimits F.obj := F.property.1
  let : F.obj.Linear k := F.property.2
  let : PreservesFiniteColimits G.obj := G.property.1
  let : G.obj.Linear k := G.property.2
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : G.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
  obtain ⟨L,α,ha⟩ := TransitiveAction.translate_quotient k F.obj G.obj ta sep (S := S) p
  let u := (tr X L).some
  refine ⟨X ⊗ i.obj L,ObjectProperty.homMk (u.hom ≫ α),⟨?_⟩⟩
  intro H a b eq
  have gp : GeneratesByFiniteSums P := fun Y => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k P Y sep⟩
  apply ObjectProperty.hom_ext
  apply TensorPresentation.natTrans_ext P gp
  apply (cancel_epi (α.app P)).mp
  apply (cancel_epi (u.hom.app P)).mp
  simpa only [Category.assoc] using
    (show (u.hom.app P ≫ α.app P) ≫ a.hom.app P = (u.hom.app P ≫ α.app P) ≫ b.hom.app P from
      congrArg (fun f : (action B T).obj (X ⊗ i.obj L) ⟶ H => f.hom.app P) eq)

omit [i.Additive] [IsTensorFunctor k i] in
include lin in
/-- Surjectivity on the functor category follows from generation by translates
in each of the two module categories. -/
theorem surjective (ta : TransitiveAction A M) (tb : TransitiveAction B N)
    (nz : ∃ m : M, ¬ IsZero m) : Surjective B T := by
  exact surjective_of_translates i T (fun X L => ⟨translateIso i T lin X L⟩) ta tb nz

end RelativeSequence
end CatLib
