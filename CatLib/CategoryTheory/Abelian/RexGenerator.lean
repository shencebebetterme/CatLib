/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:27:41 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RexExterior

/-! # Endomorphisms of the exterior Yoneda generator -/

@[expose] public section
noncomputable section
namespace CatLib.RexExterior
open CategoryTheory Limits
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M N E A : Type*} [Category.{v} A]
    [Category.{v} C] [Category.{v} M] [Category.{v} N] [Category.{v} E]
    [Abelian C] [Linear k C] [Abelian M] [Linear k M]
    [Abelian A] [Linear k A] [FiniteAbelianCategory k A]
    [Abelian N] [Linear k N] [Abelian E] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
    (G : E ≌ RightExactLinearFunctor k A M)
local notation "J" => T.tensor.obj
local notation "R" => RightExactLinearFunctor k A N
open ProjectiveEvaluation

variable [G.functor.Linear k] {P : A} [Projective P] {Z : M} {q : E}
    (e : (G.functor.obj q).obj ≅ (probe k P Z).obj)
local notation "L" => exterior T G

abbrev inclusion (X : C) := Prod.sectR X M ⋙ (J)

def onProbe (X : C) : ((L).obj (X,q)).obj ≅ (probe k P ((J).obj (X,Z))).obj := by
  let H := inclusion T X
  letI : H.Linear k := (T.tensor.property.2 X).2
  letI : H.Additive := rightExactFunctor_le_additiveFunctor _ _ H (T.tensor.property.2 X).1
  exact Functor.isoWhiskerRight e H ≪≫ postIso k P Z H

omit [Abelian E] [Linear k E] [G.functor.Linear k] in
theorem vector_pair (X : C) :
    vector (H := (L).obj (X,q)) (onProbe T G e X) = (J).map (𝟙 X ×ₘ vector (H := G.functor.obj q) e) := by
  let H := inclusion T X
  let : H.Linear k := (T.tensor.property.2 X).2
  let : PreservesFiniteColimits H := (T.tensor.property.2 X).1
  let : H.Additive := rightExactFunctor_le_additiveFunctor _ _ H (T.tensor.property.2 X).1
  exact vector_post H (H := G.functor.obj q) e

def endEquiv (X : C) :
    ((X ⟶ X) ⊗[k] (q ⟶ q)) ≃ₗ[k] ((L).obj (X,q) ⟶ (L).obj (X,q)) := by
  let := abelian k A M
  let : G.functor.Additive := Functor.additive_of_preserves_binary_products _
  let g : (q ⟶ q) ≃ₗ[k] (G.functor.obj q ⟶ G.functor.obj q) :=
    LinearEquiv.ofBijective (G.functor.mapLinearMap k)
      ⟨G.functor.map_injective,G.functor.map_surjective⟩
  exact (TensorProduct.congr (LinearEquiv.refl k _)
    (g.trans (probeEquiv (H := G.functor.obj q) e (G.functor.obj q)))).trans <|
      (T.exteriorHomEquiv X X Z ((G.functor.obj q).obj.obj P)).trans
        (probeEquiv (H := (L).obj (X,q)) (onProbe T G e X) ((L).obj (X,q))).symm

theorem endEquiv_tmul (X : C) (f : X ⟶ X) (g : q ⟶ q) :
    endEquiv T G e X (f ⊗ₜ[k] g) = (L).map (f ×ₘ g) := by
  unfold endEquiv
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq,
    TensorProduct.congr_tmul,T.exteriorHomEquiv_tmul]
  change (J).map (f ×ₘ (vector (H := G.functor.obj q) e ≫ (G.functor.map g).hom.app P)) =
    vector (H := (L).obj (X,q)) (onProbe T G e X) ≫ (J).map (f ×ₘ (G.functor.map g).hom.app P)
  rw [vector_pair,← (J).map_comp]
  simp

end CatLib.RexExterior
