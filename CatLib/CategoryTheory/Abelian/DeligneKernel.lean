/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:24:00 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneYoneda

/-! # Linear kernels on a Deligne product

Suppose an object A of the Deligne product represents the bifunctor
(X,Y) ↦ Hom(X,V(Y)) on exterior products. Morphisms of kernels then agree
with natural transformations of their functors. This is the representability
calculation in degree one of EGNO (7.81)–(7.82).
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l
variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)

/-- The representing property on exterior pairs, natural in both arguments. -/
structure HomKernel (A : E) (V : Dᵒᵖ ⥤ C) where
  equiv (X : C) (Y : D) : (T.tensor.obj.obj (X,Y) ⟶ A) ≃ₗ[k] (X ⟶ V.obj (op Y))
  natural {X X' : C} {Y Y' : D} (a : X' ⟶ X) (b : Y' ⟶ Y) (f : T.tensor.obj.obj (X,Y) ⟶ A) :
    equiv X' Y' (T.tensor.obj.map (a ×ₘ b) ≫ f) = a ≫ equiv X Y f ≫ V.map b.op

namespace HomKernel
variable {T} {A B : E} {V W : Dᵒᵖ ⥤ C} (h : T.HomKernel A V) (s : T.HomKernel B W)

/-- The matrix coefficient representing the identity of the kernel functor at Y. -/
def coefficient (Y : D) : T.tensor.obj.obj (V.obj (op Y),Y) ⟶ A :=
  (h.equiv _ _).symm (𝟙 _)

theorem factor {X : C} {Y : D} (f : T.tensor.obj.obj (X,Y) ⟶ A) :
    T.tensor.obj.map (h.equiv X Y f ×ₘ 𝟙 Y) ≫ h.coefficient Y = f := by
  apply (h.equiv X Y).injective
  rw [h.natural]
  simp [coefficient]

theorem coefficient_natural {Y Y' : D} (b : Y' ⟶ Y) :
    T.tensor.obj.map (𝟙 _ ×ₘ b) ≫ h.coefficient Y =
      T.tensor.obj.map (V.map b.op ×ₘ 𝟙 Y') ≫ h.coefficient Y' := by
  apply (h.equiv _ _).injective
  rw [h.natural,h.natural]
  simp [coefficient]

/-- The transformation induced by a morphism of kernels. -/
def transform (f : A ⟶ B) : V ⟶ W where
  app Y := s.equiv _ Y.unop (h.coefficient Y.unop ≫ f)
  naturality Y Z b := by
    have eq := congrArg (fun z => z ≫ f) (h.coefficient_natural b.unop)
    simp only [Category.assoc] at eq
    have e := congrArg (s.equiv (V.obj Y) Z.unop) eq.symm
    simpa only [s.natural, Quiver.Hom.unop_op, Quiver.Hom.op_unop, op_id, W.map_id,
      Category.id_comp, Category.comp_id] using e

/-- Postcomposition on the represented Hom bifunctor. -/
theorem transform_apply {X : C} {Y : D} (f : A ⟶ B) (p : T.tensor.obj.obj (X,Y) ⟶ A) :
    s.equiv X Y (p ≫ f) = h.equiv X Y p ≫ (h.transform s f).app (op Y) := by
  have eq := s.natural (h.equiv X Y p) (𝟙 Y) (h.coefficient Y ≫ f)
  rw [← Category.assoc,h.factor] at eq
  simpa only [op_id, W.map_id,Category.comp_id, transform] using eq

private def family (a : V ⟶ W) : T.exteriorYoneda A ⟶ T.exteriorYoneda B where
  app Z := ModuleCat.ofHom (((s.equiv Z.unop.1 Z.unop.2).symm.toLinearMap).comp
    ((Linear.rightComp k _ (a.app (op Z.unop.2))).comp ((h.equiv _ _).toLinearMap)))
  naturality X Y g := by
    ext p
    apply (s.equiv Y.unop.1 Y.unop.2).injective
    change s.equiv _ _ ((s.equiv _ _).symm (h.equiv _ _ (T.tensor.obj.map g.unop ≫ p) ≫ _)) =
      s.equiv _ _ (T.tensor.obj.map g.unop ≫ (s.equiv _ _).symm (h.equiv _ _ p ≫ _))
    have eg : g.unop = g.unop.1 ×ₘ g.unop.2 := rfl
    rw [eg,LinearEquiv.apply_symm_apply,h.natural,s.natural,LinearEquiv.apply_symm_apply]
    simp [Category.assoc,a.naturality]

/-- A map between functors is induced by a unique map of their representing kernels. -/
theorem existsUnique_transform (a : V ⟶ W) : ∃! f : A ⟶ B, h.transform s f = a := by
  obtain ⟨f,hf,hu⟩ := T.existsUnique_exteriorYoneda (h.family s a)
  have eq {g : A ⟶ B} : T.exteriorYonedaMap g = h.family s a ↔ h.transform s g = a := by
    constructor
    · intro hg
      apply NatTrans.ext
      funext Y
      have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (NatTrans.congr_app hg (op (V.obj Y,Y.unop)))) (h.coefficient Y.unop)
      change h.coefficient Y.unop ≫ g = (s.equiv _ _).symm (h.equiv _ _ (h.coefficient _) ≫ a.app Y) at he
      change s.equiv _ _ (h.coefficient Y.unop ≫ g) = _
      rw [he,LinearEquiv.apply_symm_apply,coefficient,LinearEquiv.apply_symm_apply,Category.id_comp]
    · intro hg
      ext Z p
      apply (s.equiv _ _).injective
      change s.equiv _ _ (p ≫ g) = s.equiv _ _ ((s.equiv _ _).symm (_ ≫ _))
      rw [LinearEquiv.apply_symm_apply,transform_apply,hg]
      rfl
  exact ⟨f,eq.mp hf,fun g hg => hu g (eq.mpr hg)⟩

/-- The kernel correspondence is fully faithful and linear on morphisms. -/
def homEquiv : (A ⟶ B) ≃ₗ[k] (V ⟶ W) :=
  LinearEquiv.ofBijective
    { toFun := h.transform s
      map_add' := fun f g => by ext Y; change s.equiv _ _ (_ ≫ (f + g)) = _; rw [Preadditive.comp_add,map_add]; rfl
      map_smul' := fun r f => by ext Y; change s.equiv _ _ (_ ≫ (r • f)) = _; rw [Linear.comp_smul,map_smul]; rfl }
    ⟨fun f g e => (h.existsUnique_transform s (h.transform s g)).unique e rfl,
      fun a => (h.existsUnique_transform s a).exists⟩

end HomKernel
end CatLib.DeligneTensorProduct
