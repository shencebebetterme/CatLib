/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:46:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalEnd
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Fully faithful module functors preserve internal Hom algebras -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    [F.LeftLinear C] [F.Full] [F.Faithful] {m n : M} {H : C}

/-- The same representing object works after a fully faithful module functor. -/
def embed (t : ModuleInternalHom C m n H) : ModuleInternalHom C (F.obj m) (F.obj n) H where
  homEquiv {X} := (actingHomEquiv t X).trans
    ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans
      ((μₗIso F X m).symm.homCongr (Iso.refl _)))
  homEquiv_comp := by
    intro X Y f g
    change μₗ F X m ≫ F.map (actingHomEquiv t X (f ≫ g)) ≫ 𝟙 _ =
      f ⊵ₗ F.obj m ≫ μₗ F Y m ≫ F.map (actingHomEquiv t Y g) ≫ 𝟙 _
    rw [show actingHomEquiv t X (f ≫ g) = f ⊵ₗ m ≫ actingHomEquiv t Y g from
      t.homEquiv_comp f g,Functor.map_comp,← Category.assoc (f ⊵ₗ F.obj m),
      μₗ_naturality_left,Category.assoc,Category.assoc]

theorem embed_eval (t : ModuleInternalHom C m n H) :
    (embed F t).eval = μₗ F H m ≫ F.map t.eval := by
  change μₗ F H m ≫ F.map t.eval ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem embed_algebra (t : ModuleInternalHom C m m H) :
    endAlgebra (embed F t) = endAlgebra t := by
  suffices e : composition (embed F t) (embed F t) (embed F t) = composition t t t by
    exact congrArg (fun a : MonObj H => Mon.mk H (mon:=a))
      (MonObj.ext (endAlgebra (embed F t)).mon (endAlgebra t).mon e)
  apply (embed F t).homEquiv.injective
  have ev (p : H ⊗ H ⟶ H) :
      (embed F t).homEquiv p = p ⊵ₗ F.obj m ≫ (embed F t).eval := (embed F t).homEquiv_eq p
  rw [ev,ev,composition_eval,embed_eval,← Category.assoc (composition t t t ⊵ₗ _),
    μₗ_naturality_left,Category.assoc,← Functor.map_comp,composition_eval,
    Functor.map_comp,Functor.map_comp,← Category.assoc (μₗ F (H ⊗ H) m),μₗ_associativity,
    actionHomRight_comp,Category.assoc,Category.assoc,
    ← Category.assoc (H ⊴ₗ F.map t.eval),μₗ_naturality_right,Category.assoc,Category.assoc]

/-- The canonical comparison of two representing objects is multiplicative. -/
def uniqueAlgebra {K : C} (a : ModuleInternalHom C m m H) (b : ModuleInternalHom C m m K) :
    endAlgebra a ≅ endAlgebra b := by
  let e : H ≅ K := a.uniqueUpToIso b
  have ev {Y : C} (p : Y ⟶ K) : b.homEquiv p = p ⊵ₗ m ≫ b.eval := b.homEquiv_eq p
  have ef : e.hom ⊵ₗ m ≫ b.eval = a.eval := by
    rw [← ev]
    exact b.homEquiv.apply_symm_apply a.eval
  refine Mon.mkIso e ?_ ?_
  · change identity a ≫ e.hom = identity b
    apply b.homEquiv.injective
    rw [ev,ev,comp_actionHomLeft,Category.assoc,ef,identity_eval,identity_eval]
  · change composition a a a ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ composition b b b
    apply b.homEquiv.injective
    rw [ev,ev,comp_actionHomLeft,Category.assoc,ef,composition_eval,
      comp_actionHomLeft,Category.assoc,composition_eval,MonoidalCategory.tensorHom_def,
      comp_actionHomLeft,whiskerLeft_actionHomLeft,whiskerRight_actionHomLeft]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← actionHomRight_comp_assoc,ef]
    rw [← action_exchange_assoc,ef]

end CatLib.ModuleInternalHom
