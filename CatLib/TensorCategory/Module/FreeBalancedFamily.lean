/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:39:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativePairMonoidal
public import CatLib.CategoryTheory.Abelian.DeligneChange
public import CatLib.CategoryTheory.Abelian.DelignePairLift

/-! # Extending the action of a free right module on a second module -/

@[expose] public section
noncomputable section
namespace CatLib.FreeBalanced
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe v u
open scoped MonoidalLeftAction MonoidalRightAction
open MonoidalLeftAction DeligneTensorProduct
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C L M N : Type*} [Category* C] [Category* L]
    [Category* M] [Category* N] [MonoidalCategory C]
    [Abelian C] [Linear k C] [Abelian L] [Linear k L] [Abelian M] [Linear k M]
    [Abelian N] [Linear k N] [MonoidalRightAction C N] [MonoidalLeftAction C L]
    {I : M ⥤ N}

variable (C I) in
def pure : C × M ⥤ N where
  obj p := I.obj p.2 ⊙ᵣ p.1
  map f := I.map f.2 ⊙ᵣₘ f.1
  map_id _ := by simp
  map_comp _ _ := by simp

variable (k C I) in
/-- Free right module presentation, with the acting category written first. -/
def Free : Prop :=
  ∃ T : DeligneTensorProduct.{v,u} k C M N, Nonempty (T.tensor.obj ≅ pure C I)

def Free.prod (h : Free.{v,u} k C I) : DeligneTensorProduct.{v,u} k C M N :=
  h.choose.change h.choose_spec.some

def acting : L ⥤ C × M ⥤ L × M where
  obj l := (actionRight C l).prod (𝟭 M)
  map f := {
    app p := (p.1 ⊴ₗ f) ×ₘ 𝟙 p.2
    naturality := by
      intro p q g
      ext
      · exact (action_exchange g.1 f).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id _ := by ext <;> simp; rfl
  map_comp _ _ := by ext <;> simp

variable (h : Free.{v,u} k C I)
    {W : Type u} [Category.{v} W] [Abelian W] [Linear k W]
    [LinearModuleCategory C L k]
    (V : RightExactBilinearFunctor k L M W)
local notation "J" => V.obj
local notation "K" => h.prod.tensor.obj

abbrev onPairs := acting (C := C) (M := M) ⋙ (Functor.whiskeringRight _ _ _).obj (J)

theorem onPairs_rex (l : L) : rightExactBilinear k C M W ((onPairs (C := C) V).obj l) :=
  (V.precompose (⟨actionRight C l,LinearModuleCategory.rightExact_right (k := k) _,
    LinearModuleCategory.linear_right _⟩ : RightExactLinearFunctor k C L)
    (⟨𝟭 M,inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩ : RightExactLinearFunctor k M M)).property

def family := h.prod.liftParam (onPairs V) (onPairs_rex V)
local notation "R" => family h V

theorem rex (l : L) : rightExactLinear k N W ((R).obj l) :=
  h.prod.liftParam_rex _ _ _

theorem rex_flip [RigidCategory C] (n : N) : rightExactLinear k L W ((R).flip.obj n) := by
  apply h.prod.liftParam_rex_flip (onPairs V) (onPairs_rex V)
  rintro ⟨X,m⟩
  exact rightExactLinear_comp k W (F := actionLeft L X) (G := Prod.sectL L m ⋙ (J))
    ⟨(actionLeft_exact X).2,LinearModuleCategory.linear_left _⟩ (V.property.1 m)

def cmp (l : L) (Y : C) (m : M) :
    ((R).obj l).obj (I.obj m ⊙ᵣ Y) ≅ (J).obj (Y ⊙ₗ l,m) :=
  ((h.prod.liftParamIso (onPairs V) (onPairs_rex V)).app l).app (Y,m)

@[reassoc] theorem cmp_map (l : L) {Y Z : C} {m n : M} (a : Y ⟶ Z) (b : m ⟶ n) :
    ((R).obj l).map (I.map b ⊙ᵣₘ a) ≫ (cmp h V l Z n).hom =
      (cmp h V l Y m).hom ≫ (J).map ((a ⊵ₗ l) ×ₘ b) :=
  ((h.prod.liftParamIso (onPairs V) (onPairs_rex V)).app l).hom.naturality (a ×ₘ b)

@[reassoc] theorem cmp_param {l r : L} (f : l ⟶ r) (Y : C) (m : M) :
    ((R).map f).app (I.obj m ⊙ᵣ Y) ≫ (cmp h V r Y m).hom =
      (cmp h V l Y m).hom ≫ (J).map ((Y ⊴ₗ f) ×ₘ 𝟙 m) :=
  NatTrans.congr_app ((h.prod.liftParamIso (onPairs V) (onPairs_rex V)).hom.naturality f) (Y,m)

end CatLib.FreeBalanced
