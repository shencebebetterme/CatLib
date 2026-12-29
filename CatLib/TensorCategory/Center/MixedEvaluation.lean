/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:08:43 +08:00
-/
module

public import CatLib.TensorCategory.Center.MixedMorita
public import CatLib.TensorCategory.Module.RelativeUniversal
public import CatLib.TensorCategory.Module.FunctorColimit

/-! # Evaluation of mixed Morita functors as a balanced pairing -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

universe u v w
variable {k : Type*} [Field k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (M : MoritaModule k C D) (P : MoritaModule k C E)
local notation "R" => RightExactModuleFunctor C M.carrier P.carrier k
local notation "A" => (DualModuleCategory C M.carrier k)ᴹᵒᵖ
local notation "J" => M.dual.reverseEquivalence.functor
attribute [local instance] RightExactModuleFunctor.abelian
attribute [local instance] preAction preLinear postAction mixedAction actionLeft_preservesFiniteColimits
local notation "H" => RightExactModuleFunctor C M.carrier P.carrier k
open Functor.LaxLeftLinear Functor.LaxRightLinear

/-- Evaluation in the order (object, functor). -/
def evaluate : M.carrier × (H) ⥤ P.carrier where
  obj x := x.2.obj.toFunctor.obj x.1
  map {x y} f := x.2.obj.toFunctor.map f.1 ≫ f.2.hom.hom.app y.1
  map_id x := by
    change x.2.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ = _
    simp
  map_comp {x y z} f g := by
    change x.2.obj.toFunctor.map (f.1 ≫ g.1) ≫ (f.2.hom.hom.app _ ≫ g.2.hom.hom.app _) = _
    rw [Functor.map_comp,Category.assoc,Category.assoc,
      ← f.2.hom.hom.naturality_assoc]

open Functor.OplaxMonoidal
theorem pre_assoc (m : M.carrier) (x y : D) (n : H) :
    (αₗ x y n).hom.hom.hom.app m = n.obj.toFunctor.map (αᵣ m x y).hom := by
  let t := (δ M.dual.translations x y).hom.hom.app m
  change n.obj.toFunctor.map (((M.dual.translations.map (𝟙 (x ⊗ y))).hom.hom.app m ≫ t)) ≫ 𝟙 _ =
    n.obj.toFunctor.map ((t ≫ 𝟙 _) ≫ 𝟙 _)
  rw [CategoryTheory.Functor.map_id]
  change n.obj.toFunctor.map (𝟙 _ ≫ t) ≫ 𝟙 _ = _
  simp

theorem pre_unit (m : M.carrier) (n : H) :
    (λₗ[D] n).hom.hom.hom.app m = n.obj.toFunctor.map (ρᵣ[D] m).hom := by
  let t := (η M.dual.translations).hom.hom.app m
  change n.obj.toFunctor.map ((M.dual.translations.map (𝟙 (𝟙_ D))).hom.hom.app m ≫ t) ≫ 𝟙 _ =
    n.obj.toFunctor.map ((t ≫ 𝟙 _) ≫ 𝟙 _)
  rw [CategoryTheory.Functor.map_id]
  change n.obj.toFunctor.map (𝟙 _ ≫ t) ≫ 𝟙 _ = _
  simp

/-- The balancing is the equality evaluating a precomposition. -/
def evaluated : BalancedBifunctor D M.carrier (H) P.carrier where
  toFunctor := M.evaluate P
  balance m d n := Iso.refl _
  naturality {m m' d d' n n'} f g h := by
    rw [MonoidalRightAction.actionHom_def,MonoidalLeftAction.actionHom_def]
    change (n.obj.toFunctor.map (_ ≫ _) ≫ h.hom.hom.app _) ≫ 𝟙 _ =
      𝟙 _ ≫ (n.obj.toFunctor.map _ ≫ n.obj.toFunctor.map _ ≫ h.hom.hom.app _)
    simp only [Functor.map_comp,Category.comp_id,Category.id_comp,Category.assoc]
    rfl
  associativity m x y n := by
    change (n.obj.toFunctor.map (αᵣ m x y).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 _ ≫ ((x ⊗ y) ⊙ₗ n).obj.toFunctor.map (𝟙 m) ≫ (αₗ x y n).hom.hom.hom.app m
    rw [M.pre_assoc P]
    simp
  unit m n := by
    change 𝟙 _ ≫ ((𝟙_ D) ⊙ₗ n).obj.toFunctor.map (𝟙 m) ≫ (λₗ[D] n).hom.hom.hom.app m =
      n.obj.toFunctor.map (ρᵣ[D] m).hom ≫ 𝟙 _
    rw [M.pre_unit P]
    simp

local notation "T" => M.evaluated P

theorem eval_first (n : H) {x y : M.carrier} (f : x ⟶ y) :
    ((T).first n).map f = n.obj.toFunctor.map f := Category.comp_id _

theorem eval_second (m : M.carrier) {n q : H} (g : n ⟶ q) :
    ((T).second m).map g = g.hom.hom.app m := by
  change n.obj.toFunctor.map (𝟙 m) ≫ g.hom.hom.app m = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

def evaluatedRex : RightExactBalancedFunctor D M.carrier (H) P.carrier k := by
  refine ⟨T,fun n => ?_,fun m => ?_⟩
  · have e : n.obj.toFunctor ≅ (T).first n :=
      NatIso.ofComponents (fun m => Iso.refl _) (by
        intro a b f
        rw [M.eval_first P,Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp])
    exact rightExactLinear_of_iso n.property e
  · have e : evaluation k C P.carrier m ≅ (T).second m :=
      NatIso.ofComponents (fun n => Iso.refl _) (by
        intro a b f
        rw [M.eval_second P,Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp]
        rfl)
    exact rightExactLinear_of_iso ⟨evaluation_rightExact k m,inferInstance⟩ e

end CatLib.MoritaModule
