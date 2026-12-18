/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:04:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Adjunction
public import CatLib.TensorCategory.Module.InternalHomExactness
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import Mathlib.CategoryTheory.Limits.Shapes.End

/-! # Internal Hom projections exhibit the right adjoint as an end -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open Opposite ModuleInternalHom
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M] [FiniteTensorCategory k C] [MonoidalLeftAction C M]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))

/-- The integrand (m,n) ↦ [m,F(n)]. -/
def integrand (F : M ⥤ M) : Mᵒᵖ ⥤ M ⥤ C where
  obj m := F ⋙ functor (h m.unop)
  map {m n} f := {
    app x := precompose (h n.unop (F.obj x)) (h m.unop _) f.unop
    naturality x y g := by
      apply (actingHomEquiv (h n.unop (F.obj y)) _).injective
      change actingHomEquiv _ _ ((functor (h m.unop)).map (F.map g) ≫ _) =
        actingHomEquiv _ _ (_ ≫ (functor (h n.unop)).map (F.map g))
      erw [homEquiv_precompose, homEquiv_postcompose (h n.unop) (F.map g)]
      have e {u v : M} {Y Z : C} (a : ModuleInternalHom C u v Y) (t : Z ⟶ Y) :
          actingHomEquiv a Z t = t ⊵ₗ u ≫ a.eval := a.homEquiv_eq t
      erw [e, functor_map_eval, precompose, Equiv.apply_symm_apply, assoc]
      rfl }
  map_id m := by
    apply NatTrans.ext
    funext x
    exact (sourceFunctor (fun u => h u (F.obj x))).map_id m
  map_comp {m n p} f g := by
    apply NatTrans.ext
    funext x
    exact (sourceFunctor (fun u => h u (F.obj x))).map_comp f g

variable [Abelian M] [Linear k M] [LinearModuleCategory C M k]
    {R : RightExactLinearFunctor k M M ⥤ C} (a : action k C M ⊣ R)
    (F : RightExactLinearFunctor k M M)

/-- Projection to the component at m, obtained by transposing the counit. -/
def projection (m : M) : R.obj F ⟶ H m (F.obj.obj m) :=
  (actingHomEquiv (h m _) _).symm ((a.counit.app F).hom.app m)

theorem at_projection {T : C} (p : T ⟶ R.obj F) (m : M) :
    actingHomEquiv (h m _) _ (p ≫ projection h a F m) = (homEquiv k a T F p).app m := by
  have e {u v : M} {Y Z : C} (b : ModuleInternalHom C u v Y) (t : Z ⟶ Y) :
      actingHomEquiv b Z t = t ⊵ₗ u ≫ b.eval := b.homEquiv_eq t
  erw [e, comp_actionHomLeft, assoc, ← e (h m (F.obj.obj m)), projection, Equiv.apply_symm_apply, homEquiv_app]

def wedge : Wedge (integrand h F.obj) :=
  Wedge.mk (R.obj F) (projection h a F) fun i j f => by
    apply (actingHomEquiv (h i (F.obj.obj j)) _).injective
    change actingHomEquiv _ _ (_ ≫ (functor (h i)).map (F.obj.map f)) =
      actingHomEquiv _ _ (_ ≫ precompose (h i _) (h j _) f)
    erw [homEquiv_postcompose (h i) (F.obj.map f), homEquiv_precompose, projection, projection,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ((a.counit.app F).hom.naturality f).symm

def fromWedge (w : Wedge (integrand h F.obj)) : actionLeft M w.pt ⟶ F.obj where
  app m := actingHomEquiv (h m _) _ (w.ι m)
  naturality i j f := by
    have e := congrArg (actingHomEquiv (h i (F.obj.obj j)) w.pt) (Wedge.condition w f)
    change actingHomEquiv _ _ (_ ≫ (functor (h i)).map (F.obj.map f)) =
      actingHomEquiv _ _ (_ ≫ precompose (h i _) (h j _) f) at e
    erw [homEquiv_postcompose (h i) (F.obj.map f), homEquiv_precompose] at e
    exact e.symm

/-- Theorem 3.4. The actual counit wedge is limiting. -/
def isLimit : IsLimit (wedge h a F) := by
  refine Multifork.IsLimit.mk _ (fun w => (homEquiv k a w.pt F).symm (fromWedge h F w)) ?_ ?_
  · intro w i
    apply (actingHomEquiv (h i (F.obj.obj i)) _).injective
    change actingHomEquiv _ _ (_ ≫ projection h a F i) = _
    rw [at_projection, LinearEquiv.apply_symm_apply]
    rfl
  · intro w g e
    apply (homEquiv k a _ F).injective
    rw [LinearEquiv.apply_symm_apply]
    ext i
    rw [← at_projection]
    exact congrArg (actingHomEquiv (h i _) w.pt) (e i)

include a in
theorem hasEnd : HasEnd (integrand h F.obj) :=
  ⟨⟨wedge h a F, isLimit h a F⟩⟩

end CatLib.ActionEnd
