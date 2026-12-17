/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:12:54 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Representative
public import CatLib.TensorCategory.Tannaka.Automorphisms
public import CatLib.TensorCategory.Tannaka.GroupLikes

/-! # Translations on the representing coalgebra

The tensor automorphisms of a represented fiber functor are the group-like
elements of `F(P)`. A tangent vector at a group-like defines a coderivation
after translation by the inverse. Thus in characteristic zero every tangent
vector vanishes and the group-like elements form a basis when the ordinary
flip lifts to the source category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open Coalgebra

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]

/-- The ordinary flip on `F(X) ⊗ F(Y)` lifts to a morphism `X ⊗ Y → Y ⊗ X`.
Only this lifting property, which also makes sense before choosing a braiding
on `C`, is needed to obtain a cocommutative coalgebra. -/
def LiftsFlip (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] : Prop :=
  ∀ X Y, ∃ f : X ⊗ Y ⟶ Y ⊗ X, μ F X Y ≫ F.map f =
    (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X

theorem liftsFlip_of_braided [BraidedCategory C] (V : C ⥤ ModuleCat.{w} k) [V.Braided] :
    LiftsFlip V := fun X Y => ⟨_, Functor.LaxBraided.braided (F := V) X Y⟩

namespace Representative
variable [Preadditive C] [Linear k C] (r : Representative F)
attribute [local instance] coalgebra

theorem cocommutative (hf : LiftsFlip F) : Coalgebra.IsCocomm k (F.obj r.P) := by
  obtain ⟨f,hf⟩ := hf r.P r.P
  let d := (r.e _).symm ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point))
  have df : d ≫ f = d := by
    apply r.hom_ext
    rw [F.map_comp, ModuleCat.comp_apply, r.map_point,
      show r.e _ d = _ from LinearEquiv.apply_symm_apply _ _]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) (r.point ⊗ₜ[k] r.point)
  have flip : F.map f ≫ δ F _ _ = δ F r.P r.P ≫ (β_ _ _).hom := by
    apply (cancel_epi (μ F r.P r.P)).mp
    rw [← Category.assoc, hf, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
      Functor.Monoidal.μ_δ_assoc]
  constructor
  change ModuleCat.Hom.hom ((F.map d ≫ δ F r.P r.P) ≫ (β_ _ _).hom) =
    ModuleCat.Hom.hom (F.map d ≫ δ F r.P r.P)
  rw [Category.assoc, ← flip, ← Category.assoc, ← F.map_comp, df]

/-- Evaluate a natural operator on a pure tensor by acting with its
coproduct on the two represented vectors. -/
theorem tensor_act (z : F.obj r.P) {X Y : C} (x : F.obj X) (y : F.obj Y) :
    (δ F X Y).hom (((r.act z).app (X ⊗ Y)).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      TensorProduct.map (F.map ((r.e X).symm x)).hom (F.map ((r.e Y).symm y)).hom
        (comul z) := by
  let d := (r.e _).symm ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point))
  let f := (r.e X).symm x
  let g := (r.e Y).symm y
  have repr : (r.e _).symm ((μ F X Y).hom (x ⊗ₜ[k] y)) = d ≫ (f ⊗ₘ g) := by
    apply (r.e _).injective
    rw [LinearEquiv.apply_symm_apply, r.natural,
      show r.e _ d = _ from LinearEquiv.apply_symm_apply _ _]
    have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural F f g))
      (r.point ⊗ₜ[k] r.point)
    change (μ F X Y).hom ((F.map f).hom r.point ⊗ₜ[k] (F.map g).hom r.point) = _ at eq
    rwa [r.map_point, r.map_point, show r.e _ f = x from LinearEquiv.apply_symm_apply _ _,
      show r.e _ g = y from LinearEquiv.apply_symm_apply _ _] at eq
  rw [r.act_apply, repr, F.map_comp]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (δ_natural F f g)) ((F.map d).hom z)).symm

/-- A group-like vector acts by a monoidal endomorphism. -/
theorem isMonoidal_act {g : F.obj r.P} (hg : IsGroupLikeElem k g) :
    NatTrans.IsMonoidal (r.act g) where
  unit := by
    apply (cancel_mono (η F)).mp
    rw [Functor.Monoidal.ε_η]
    apply ModuleCat.hom_ext
    apply (LinearMap.ringLmapEquivSelf k k k).injective
    change (η F).hom (((r.act g).app _).hom ((ε F).hom (1 : k))) = 1
    rw [r.act_apply]
    exact hg.counit_eq_one
  tensor X Y := by
    apply (cancel_mono (δ F X Y)).mp
    rw [Category.assoc ((r.act g).app X ⊗ₘ _), Functor.Monoidal.μ_δ, Category.comp_id]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (δ F X Y).hom (((r.act g).app _).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      ((r.act g).app X).hom x ⊗ₜ[k] ((r.act g).app Y).hom y
    rw [r.tensor_act, hg.comul_eq_tmul_self, TensorProduct.map_tmul, r.act_apply, r.act_apply]

/-- Translation by a natural operator intertwines the coproduct with
the conjugate of the operator on `F(P ⊗ P)`. -/
private theorem translate (z x : F.obj r.P) :
    comul (((r.act z).app r.P).hom x) =
      (δ F r.P r.P).hom (((r.act z).app _).hom ((μ F r.P r.P).hom (comul x))) := by
  let d := (r.e _).symm ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point))
  have back : (μ F r.P r.P).hom (comul x) = (F.map d).hom x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.δ_μ F _ _))
      ((F.map d).hom x)
  rw [back]
  exact congrArg (δ F r.P r.P).hom
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((r.act z).naturality d).symm) x)

/-- Translation of a relative primitive vector differentiates translation
by the underlying group-like. -/
theorem translate_primitive {g t : F.obj r.P}
    (ht : comul t = g ⊗ₜ[k] t + t ⊗ₜ[k] g) (x : F.obj r.P) :
    let G := ((r.act g).app r.P).hom
    let T := ((r.act t).app r.P).hom
    comul (T x) = TensorProduct.map G T (comul x) + TensorProduct.map T G (comul x) := by
  intro G T
  rw [r.translate t x]
  induction comul (R := k) x with
  | tmul a b =>
    rw [r.tensor_act, ht, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp only [G, T, TensorProduct.map_tmul, r.act_apply]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    rw [add_add_add_comm]

theorem translate_groupLike {g : F.obj r.P} (hg : IsGroupLikeElem k g) (x : F.obj r.P) :
    let G := ((r.act g).app r.P).hom
    comul (G x) = TensorProduct.map G G (comul x) := by
  intro G
  rw [r.translate g x]
  induction comul (R := k) x with
  | tmul a b =>
    rw [r.tensor_act, hg.comul_eq_tmul_self]
    simp only [G, TensorProduct.map_tmul, r.act_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

end Representative
end CatLib.Tannaka
