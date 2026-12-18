/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:58:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Matrix
public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import Mathlib.CategoryTheory.IsoCat

/-! # Strict comparison for the double -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]

open TensorIdentityAut

section Transport
omit [IsBimonad T] [MonoidalCategory C] in
theorem transport_algebra (M : T.Algebra) {Y : C} (e : M.A ≅ Y) :
    ∃ (a : T.obj Y ⟶ Y) (_u : T.η.app Y ≫ a = 𝟙 Y)
      (_m : T.μ.app Y ≫ a = T.map a ≫ a),
      T.map e.hom ≫ a = M.a ≫ e.hom := by
  refine ⟨T.map e.inv ≫ M.a ≫ e.hom,?_,?_,?_⟩
  · erw [← T.unit_naturality_assoc C e.inv,← assoc (T.η.app _),M.unit,id_comp,e.inv_hom_id]
  · erw [← T.μ.naturality_assoc e.inv,← assoc (T.μ.app _),M.assoc,assoc,T.map_comp,T.map_comp,
      assoc,assoc,← T.map_comp_assoc e.hom e.inv,e.hom_inv_id,T.map_id,id_comp]
    rfl
  · rw [← T.map_comp_assoc,e.hom_inv_id,T.map_id,id_comp]

theorem center_ext {X : C} {a b : T.obj X ⟶ X} {u v h k}
    {p : HalfBraiding (⟨X,a,u,v⟩ : T.Algebra)} {q : HalfBraiding (⟨X,b,h,k⟩ : T.Algebra)}
    (f : Center.Hom (C := T.Algebra) ⟨_,p⟩ ⟨_,q⟩) (hf : f.f.f = 𝟙 X) :
    (⟨_,p⟩ : Center T.Algebra) = ⟨_,q⟩ := by
  have r : T.map f.f.f ≫ b = a ≫ f.f.f := f.f.h
  rw [hf,T.map_id,id_comp,comp_id] at r
  subst b
  have w : f.f = 𝟙 _ := Monad.Algebra.Hom.ext hf
  have d : p.β = q.β := by
    funext M
    apply Iso.ext
    have t : f.f ▷ M ≫ (q.β M).hom = (p.β M).hom ≫ M ◁ f.f := f.comm M
    rw [w,id_whiskerRight,id_comp,whiskerLeft_id,comp_id] at t
    exact t.symm
  cases p
  cases q
  congr

end Transport

namespace Relative
variable (P : Relative T.forget) [RigidCategory C] [RigidCategory T.Algebra]

abbrev comparison := Monad.comparison P.doubleAdjunction

theorem comparison_injective : Function.Injective P.comparison.obj := by
  rintro ⟨⟨X,a,u,v⟩,p⟩ ⟨⟨Y,b,h,k⟩,q⟩ e
  have eq : X = Y := congrArg Monad.Algebra.A e
  subst Y
  let f := P.comparison.preimage (eqToHom e)
  apply center_ext f
  have d := congrArg P.double.forget.map (P.comparison.map_preimage (eqToHom e))
  rw [eqToHom_map] at d
  exact d

theorem comparison_surjective : Function.Surjective P.comparison.obj := by
  rintro ⟨Y,b,h,k⟩
  let M : P.double.Algebra := ⟨Y,b,h,k⟩
  let V := P.comparison.objPreimage M
  let e := P.comparison.objObjPreimageIso M
  let i : V.1.A ≅ Y := P.double.forget.mapIso e
  obtain ⟨a,u,m,w⟩ := transport_algebra V.1 i
  let N : T.Algebra := ⟨Y,a,u,m⟩
  let j : V.1 ≅ N := Monad.Algebra.isoMk i w
  let W : Center T.Algebra := ⟨N,transportHalfBraiding V.2 j⟩
  let g : V ≅ W := transportCenterIso V j
  let l := (P.comparison.mapIso g).symm ≪≫ e
  have t : l.hom.f = 𝟙 Y := congrArg (fun r => T.forget.map ((Center.forget _).map r)) g.inv_hom_id
  have r : P.double.map l.hom.f ≫ b = (P.comparison.obj W).a ≫ l.hom.f := l.hom.h
  erw [t,P.double.toFunctor.map_id,id_comp,comp_id] at r
  refine ⟨W,?_⟩
  change (⟨Y,(P.comparison.obj W).a,_,_⟩ : P.double.Algebra) = ⟨Y,b,h,k⟩
  congr 1
  exact r.symm

instance comparison_iso : P.comparison.IsIso where
  bijective_obj := ⟨P.comparison_injective,P.comparison_surjective⟩

def centerIsomorphism : IsoCat (Center T.Algebra) P.double.Algebra := P.comparison.asIsomorphism

open scoped Centralizer
open Functor.LaxMonoidal

theorem strict_tensor (V W : Center T.Algebra) :
    (μ P.comparison V W).f = 𝟙 (V.1.A ⊗ W.1.A) :=
  comp_id _

theorem strict_unit : (ε P.comparison).f = 𝟙 (𝟙_ C) := comp_id _

theorem inverse_over :
    P.centerIsomorphism.inverse ⋙ Center.forget T.Algebra ⋙ T.forget = P.double.forget := by
  change P.centerIsomorphism.inverse ⋙ P.centerIsomorphism.functor ⋙ P.double.forget = _
  rw [← Functor.assoc,P.centerIsomorphism.counit_eq,Functor.id_comp]

end Relative
end CatLib.HopfDouble
