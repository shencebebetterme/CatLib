/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:18:45 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.BaseComparison

/-! # A functor extending the balanced diagram is graded and exact -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}


attribute [local instance] SubcategoryAction.left SubcategoryAction.right SubcategoryAction.submodule
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped CategoryTheory.Prod
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable [MonoidalPreadditive C] [∀ m : M, (actionRight C m).Additive]
    (s : γ.Strong) (W : GradedModule γ I M) (x : I)

variable {N : Type*} [Category* N] [Abelian N] [MonoidalLeftAction C N]
    [∀ n : N, (actionRight C n).Additive] (V : GradedModule γ I N)
local notation "A" => (γ.sector x x).obj.FullSubcategory
local notation "P₀" => (W.part x).obj
local notation "Q₀" => (V.part x).obj
local notation "P₁" => (W.part x).obj.FullSubcategory
local notation "Q₁" => (V.part x).obj.FullSubcategory

open MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction ModuleFunctor.toRightLinear
variable (T : W.Slice x V)
local notation "J" => T.obj.toFunctor
local notation "R" => W.pair x
local notation "S" => W.input x V T

namespace GradedModule
variable (F : M ⥤ N)
    (e : (W.pair x).postcompose F ≅ W.input x V T)
local notation "δ" => e.hom.hom
local notation "u" => (𝟙_ C)

variable [MulAction.IsPretransitive G I]

include s e in
theorem preserves_parts {y : I} (p : (W.part y).obj m) : (V.part y).obj (F.obj m) := by
  let b := s.splitting W x y
  let a : (W.part y).obj.FullSubcategory := ⟨m,p⟩
  let n := b.R.obj a
  let h : F.obj m ≅ b.U ⊙ₗ ((J).obj n).obj :=
    F.mapIso (b.v.app a) ≪≫ (BalancedBifunctor.forget.mapIso e).app (b.U,n)
  apply (V.part y).obj.prop_of_iso h.symm
  have t : (γ.sector x y).obj b.U :=
    in_sector (s.first _) (Crossed.rep_smul x y)
  exact sector_act V t ((J).obj n).property

include s e in
theorem preserves_limits [F.Additive] [∀ X : C, PreservesFiniteLimits (actionLeft M X)]
    [∀ X : C, PreservesFiniteLimits (actionLeft N X)] : PreservesFiniteLimits F := by
  apply BalancedBifunctor.Splitting.leftExact W.decomposition (s.splitting W x)
  intro X
  have : PreservesFiniteLimits (J) := T.property.1
  have : PreservesFiniteLimits ((V.pair x).second X) :=
    preservesFiniteLimits_of_natIso (V.secondIso x X)
  let a : (J) ⋙ (V.pair x).second X ≅ (R).second X ⋙ F :=
    Functor.isoWhiskerLeft (Prod.sectR X (P₁)) (BalancedBifunctor.forget.mapIso e.symm)
  exact preservesFiniteLimits_of_natIso a

variable [F.LeftLinear C]
    (fac : ∀ (X Y : C) (n : (W.part x).obj.FullSubcategory),
      μₗ F X (Y ⊙ₗ n.obj) ≫ F.map (αₗ X Y n.obj).inv ≫ e.hom.hom.app (X ⊗ Y,n) =
        X ⊴ₗ e.hom.hom.app (Y,n) ≫ (αₗ X Y (T.obj.toFunctor.obj n).obj).inv)

include s fac in
theorem realize [F.Additive] [PreservesFiniteColimits F]
    [∀ X : C, PreservesFiniteLimits (actionLeft M X)]
    [∀ X : C, PreservesFiniteLimits (actionLeft N X)] :
    ∃ H : W.Graded V, Nonempty ((W.restriction x V).obj H ≅ T) := by
  let H : W.Graded V := ⟨⟨F⟩,⟨preserves_limits s W x V T F e,inferInstanceAs
    (PreservesFiniteColimits F)⟩,fun _ _ p => preserves_parts s W x V T F e p⟩
  let z : (W.restrict x V H).obj.toFunctor ≅ (J) :=
    NatIso.ofComponents (fun n => (Q₀).isoMk (baseIso W x V T F e n))
      (fun {_ _} f => (Q₀).hom_ext (base_nat W x V T F e f))
  have l : IsModuleNatTrans (A) z.hom := by
    intro d n
    apply (Q₀).hom_ext
    change μₗ F d.obj n.obj ≫ (baseIso W x V T F e (d ⊙ₗ n)).hom =
      d.obj ⊴ₗ (baseIso W x V T F e n).hom ≫ (μₗ (J) d n).hom
    rw [base_balance,← assoc,base_action W x V T F e fac]
  exact ⟨H,⟨ObjectProperty.isoMk _ (ModuleFunctor.isoMk z l (IsModuleNatTrans.inv z l))⟩⟩

end GradedModule
end CatLib.TensorGrading
