/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:55:09 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Construction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadMap

/-! # Transport along any comparison over the target -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
open scoped Bimonad
open Bimonad SchemeAction RelativeCenter

namespace SchemeAction
variable (k : Type u) [Field k] {C D : Type*} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
  [F.Additive] [F.Monoidal] [IsTensorFunctor k F] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
open Bimonad.Cross Functor.OplaxMonoidal

omit [FiniteTensorCategory k C] in
theorem push_cocommutative {M N : D ⥤ D} [M.OplaxMonoidal] [N.OplaxMonoidal]
    (e : M ≅ N) (t : ∀ X Y, e.hom.app (X ⊗ Y) ≫ δ N X Y =
      δ M X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y))
    (h : ∀ (x : M.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D), left M x X = right M x X)
    (x : N.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) : left N x X = right N x X := by
  have t' (X Y : D) := reassoc_of% t X Y
  rw [← cancel_epi (e.hom.app X),left,right,Induced.l,Induced.r,assoc,assoc,
    ← e.hom.naturality_assoc,← e.hom.naturality_assoc,t',t']
  have w := congrArg (fun g => g ≫ e.hom.app X) (h (e.hom.app (𝟙_ D) ≫ x) X)
  simp only [left,right,Induced.l,Induced.r,assoc,← leftUnitor_naturality,
    ← rightUnitor_naturality,comp_whiskerRight,whiskerLeft_comp] at w
  rw [← tensorHom_id x,← id_tensorHom _ x,tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,comp_id]
  simpa only [MonoidalCategory.tensorHom_def,assoc,comp_whiskerRight,whiskerLeft_comp,
    whisker_exchange_assoc] using w

variable {H : Type u} [Ring H] [HopfAlgebra k H] {T : Monad D} [IsBimonad T]

omit [F.Additive] [IsTensorFunctor k F] in
theorem Over.exact (s : Family k H T) (w : Over k F s) :
    letI := a.leftAdjointOplaxMonoidal
    PreservesFiniteLimits a.toMonad.toFunctor ∧ PreservesFiniteColimits a.toMonad.toFunctor ∧
      Cocommutative a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  let := s.additive
  let := s.linear
  let := s.lex
  let := s.rex
  obtain ⟨J,ej,mj,lj,φ,τ⟩ := w
  let : φ.symm.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal φ.inv)
  let r := monadMap a T.adj J φ.symm
  let e : T.toFunctor ≅ a.toMonad.toFunctor := (monadToFunctor D).mapIso (asIso r)
  have t (X Y : D) : e.hom.app (X ⊗ Y) ≫ δ a.toMonad.toFunctor X Y =
      δ T.toFunctor X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y) := by
    have u := (bimonadMap a T.adj J φ.symm).tensor X Y
    change r.app _ ≫ _ = (δ T.toFunctor X Y ≫ 𝟙 _) ≫ (r.app X ⊗ₘ r.app Y) at u
    rw [comp_id] at u
    exact u
  have h (x : T.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) :
      left T.toFunctor x X = right T.toFunctor x X := by
    simpa only [left,right,Induced.l,Induced.r,assoc] using s.cocommutative T x X
  refine ⟨preservesFiniteLimits_of_natIso e,preservesFiniteColimits_of_natIso e,fun x X => ?_⟩
  simpa only [left,right,Induced.l,Induced.r,assoc] using push_cocommutative k e t h x X

end SchemeAction
end CatLib