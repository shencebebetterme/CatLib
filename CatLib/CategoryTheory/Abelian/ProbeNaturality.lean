/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:30:32 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeInjective
public import CatLib.CategoryTheory.Abelian.ProjectiveMonadic

/-! # Naturality of both Yoneda descriptions of a probe -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits Opposite FiniteCopower Category
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 650000
universe v
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M] [Abelian N] [Linear k N]
    {P Q : M} [Projective P] [Projective Q] {X Y : N}

def yonedaLinear (k : Type v) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M] [Abelian N] [Linear k N]
    (P : M) [Projective P] (X : N) (F : RightExactLinearFunctor k M N) :
    (probe k P X ⟶ F) ≃ₗ[k] (X ⟶ F.obj.obj P) where
  toEquiv := yoneda k P X F
  map_add' f g := Preadditive.comp_add _ _ _ (column k P X) (f.hom.app P) (g.hom.app P)
  map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _

def changeProbe (f : P ⟶ Q) (g : X ⟶ Y) : probe k Q X ⟶ probe k P Y :=
  extend (F := probe k P Y) (g ≫ column k P Y ≫ (probe k P Y).obj.map f)

theorem change_extend (f : P ⟶ Q) (g : X ⟶ Y)
    {F : RightExactLinearFunctor k M N} (u : Y ⟶ F.obj.obj P) :
    changeProbe (k := k) f g ≫ extend (F := F) u =
      extend (F := F) (g ≫ u ≫ F.obj.map f) := by
  apply probe_ext
  change column k Q X ≫ (changeProbe f g).hom.app Q ≫ (extend (F := F) u).hom.app Q = _
  rw [← assoc,changeProbe,column_extend,column_extend,assoc,assoc,(extend (F := F) u).hom.naturality,
    ← assoc (column ..),column_extend]

theorem column_map (X : N) (k : Type v) [Field k] [Linear k M] [FiniteAbelianCategory k M]
    [Linear k N] (P : M) [Projective P] {Z : M} (v : P ⟶ Z) :
    column k P X ≫ (probe k P X).obj.map v = ι k (P ⟶ Z) X v := by
  let V := (linearCoyoneda k M).obj (op P)
  let (x : M) : Module.Finite k (V.obj x) := inferInstanceAs (Module.Finite k (P ⟶ x))
  change ι k (V.obj P) X (𝟙 P) ≫ (ofFunctor k V X).map v = _
  rw [ι_ofFunctor_map]
  exact congrArg (ι k (P ⟶ Z) X) (id_comp v)

namespace Partner
variable (d : Partner k P) (e : Partner k Q)

def move (f : P ⟶ Q) : d.obj ⟶ e.obj :=
  (e.dual d.obj).symm ((d.dual d.obj (𝟙 _)).comp (Linear.leftComp k _ f))

omit [FiniteAbelianCategory k M] [Projective P] [Projective Q] in
theorem move_dual (f : P ⟶ Q) {Z : M} (q : Z ⟶ d.obj) (v : Q ⟶ Z) :
    e.dual Z (q ≫ d.move e f) v = d.dual Z q (f ≫ v) := by
  rw [e.natural,move,LinearEquiv.apply_symm_apply]
  change d.dual _ (𝟙 _) (f ≫ v ≫ q) = _
  rw [← assoc,← d.natural,comp_id]

theorem change_projection (f : P ⟶ Q) (g : X ⟶ Y) {Z : M} (q : Z ⟶ d.obj) :
    (changeProbe f g).hom.app Z ≫ d.projection Y q = e.projection X (q ≫ d.move e f) ≫ g := by
  apply FiniteCopower.hom_ext k (V := Q ⟶ Z)
  intro v
  rw [← column_map X k Q v,assoc,assoc,(changeProbe (k := k) f g).hom.naturality_assoc,
    ← assoc,changeProbe,column_extend,assoc,assoc,← Functor.map_comp_assoc,← assoc (column ..),
    column_map,← assoc (column ..),column_map]
  unfold projection
  rw [pair,pair_assoc,d.move_dual,Linear.smul_comp,Linear.comp_smul,id_comp,comp_id]

def intoProbe (F : RightExactLinearFunctor k M N) (X : N) :
    (F ⟶ probe k P X) ≃ (F.obj.obj d.obj ⟶ X) where
  toFun u := u.hom.app d.obj ≫ d.projection X (𝟙 _)
  invFun := d.lift X F
  left_inv := d.lift_eq X F
  right_inv u := by
    change d.liftAt X F u _ ≫ _ = _
    rw [liftAt_projection,F.obj.map_id,id_comp]

end Partner

end CatLib.ProjectiveEvaluation
