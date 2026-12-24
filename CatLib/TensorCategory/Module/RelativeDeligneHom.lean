/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:44:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedRightExact
public import CatLib.TensorCategory.Module.AdjointLineator
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.CategoryTheory.LinearAdjunction

/-! # Hom spaces of exterior pairs in the balanced Deligne product

The orbit adjunction lifts to left modules. Its right adjoint on an exterior
object can be computed by evaluation at the tensor unit, since the internal
Hom is a module functor. See Douglas, Schommer-Pries and Snyder 3.3 (3).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v u w z

namespace LeftActionModules
open ModuleAdjunction Functor.LaxLeftLinear Functor.OplaxLeftLinear
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] (A : C) [MonObj A]

/-- An adjunction with mate lineators lifts to the categories of left modules. -/
def mapAdjunction {F : ModuleFunctor C M N} {G : ModuleFunctor C N M}
    (j : F.toFunctor ⊣ G.toFunctor)
    (mate : ∀ X : C, ∀ n : N, F.toFunctor.map (μₗ G.toFunctor X n) ≫ j.counit.app (X ⊙ₗ n) =
      δₗ F.toFunctor X (G.toFunctor.obj n) ≫ X ⊴ₗ j.counit.app n) :
    (map A).obj F ⊣ (map A).obj G where
  unit := (mapId A M).hom ≫ (map A).map (moduleUnit j mate) ≫ (mapComp A F G).inv
  counit := (mapComp A G F).hom ≫ (map A).map (moduleCounit j mate) ≫ (mapId A N).inv
  left_triangle_components m := by
    apply Monad.Algebra.Hom.ext
    change F.toFunctor.map (𝟙 _ ≫ j.unit.app m.A ≫ 𝟙 _) ≫
      (𝟙 _ ≫ j.counit.app (F.toFunctor.obj m.A) ≫ 𝟙 _) = 𝟙 _
    simp
  right_triangle_components n := by
    apply Monad.Algebra.Hom.ext
    change (𝟙 _ ≫ j.unit.app (G.toFunctor.obj n.A) ≫ 𝟙 _) ≫
      G.toFunctor.map (𝟙 _ ≫ j.counit.app n.A ≫ 𝟙 _) = 𝟙 _
    simp

/-- On a free orbit, applying a module functor commutes with the exterior pairing. -/
def mapExteriorIso (G : ModuleFunctor C N C) (L : LeftActionModules C A) (n : N) :
    ((map A).obj G).obj ((exterior A).obj (L,n)) ≅ L ⊙ᵣ G.toFunctor.obj n := by
  let F := (ModuleFunctor.regularAction C N).obj n
  let e : F.comp G ≅ (ModuleFunctor.regularAction C C).obj (G.toFunctor.obj n) :=
    (ModuleFunctor.regularComparison (F.comp G)).symm ≪≫
      (ModuleFunctor.regularAction C C).mapIso (G.toFunctor.mapIso (λₗ[C] n))
  exact (mapComp A F G).app L ≪≫ ((map A).mapIso e).app L

end LeftActionModules

namespace LeftActionModules

variable (k : Type*) [Field k] {C N : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    {A : C} [MonObj A]

/-- Adjunction in the second variable computes morphisms in the algebra model.
No projectivity or exactness of the internal Hom functor is required. -/
def exteriorHomLinearEquiv (L K : LeftActionModules C A) {n q : N} {Y : C}
    (h : ModuleInternalHom C n q Y) :
    ((exterior A).obj (L,n) ⟶ (exterior A).obj (K,q)) ≃ₗ[k] (L ⟶ K ⊙ᵣ Y) := by
  choose H rep using fun t : N => ModuleInternalHom.exists_rep (C := C) k n t
  let t := fun v => (rep v).some
  let F : ModuleFunctor C C N := actionRightModuleFunctor n
  let j : F.toFunctor ⊣ ModuleInternalHom.functor t := ModuleInternalHom.actionAdjunction t
  letI := ModuleAdjunction.rightAdjointLinear (C := C) j
  let G : ModuleFunctor C N C := { toFunctor := ModuleInternalHom.functor t, linear := inferInstance }
  let a := mapAdjunction A (F := F) (G := G) j (ModuleAdjunction.lineator_counit j)
  let i : G.toFunctor.obj q ≅ Y := (t q).uniqueUpToIso h
  let e := mapExteriorIso A G K q ≪≫ (MonoidalRightAction.actionLeft C K).mapIso i
  let U := (map A).obj F
  letI : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  letI : U.Additive := ⟨fun {_ _ f g} => Monad.Algebra.Hom.ext
    ((actionRight C n).map_add (f := f.f) (g := g.f))⟩
  letI : U.Linear k := ⟨fun f r => Monad.Algebra.Hom.ext
    ((actionRight C n).map_smul r f.f)⟩
  exact (LinearAdjunction.homEquiv k a L ((exterior A).obj (K,q))).symm.trans
    (Linear.homCongr k (Iso.refl L) e)

end LeftActionModules

namespace ModuleInternalHom

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteMultitensorCategory k C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  [LinearModuleCategory Cᴹᵒᵖ M k]

/-- An orbit functor in a finite linear action is additive. -/
theorem orbitAdditive (D k : Type*) [Field k] [Category* D] [FiniteMultitensorCategory k D]
    {T : Type*} [Category* T] [Abelian T] [Linear k T] [MonoidalLeftAction D T]
    [LinearModuleCategory D T k] (t : T) : (actionRight D t).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The right action version of the internal Hom formula. Reversing the
tensor product puts the right module internal Hom on the left. -/
def rightHomActLinearEquiv {m p : M} {X : C}
    (h : ModuleInternalHom Cᴹᵒᵖ m p (mop X)) (Y : C) :
    (m ⟶ p ⊙ᵣ Y) ≃ₗ[k] (𝟙_ C ⟶ X ⊗ Y) := by
  letI : (actionRight Cᴹᵒᵖ m).Additive := orbitAdditive Cᴹᵒᵖ k m
  let a := h.actTarget (mop Y) ((mop Y)ᘁ)
  let U := (unmopEquiv C).functor
  letI : U.Linear k := ⟨fun _ _ => rfl⟩
  letI : U.Additive := ⟨rfl⟩
  let e : (𝟙_ Cᴹᵒᵖ ⟶ mop Y ⊗ mop X) ≃ₗ[k] (𝟙_ C ⟶ X ⊗ Y) :=
    LinearEquiv.ofBijective (U.mapLinearMap k (X := 𝟙_ Cᴹᵒᵖ) (Y := mop Y ⊗ mop X))
      ⟨U.map_injective, U.map_surjective⟩
  exact (Linear.homCongr k (λₗ[Cᴹᵒᵖ] m).symm (Iso.refl _)).trans
    ((actingHomLinearEquiv k a (𝟙_ Cᴹᵒᵖ)).symm.trans e)

end ModuleInternalHom

namespace RelativeDeligneTensorProduct

open Functor.LeftLinear
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
  {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [LinearModuleCategory C N k]
  {P : Type (max z v)} [Category.{v} P] [Abelian P] [Linear k P]
  (T : RelativeDeligneTensorProduct.{v,max z v} (C := C) (M := M) (N := N) (P := P) k)

/-- The Hom formula of Theorem 3.3 (3), for any representatives of the two
internal Homs. Only the first input needs a presentation by an algebra. -/
def exteriorHomLinearEquiv {m p : M} {n q : N} {X Y : C}
    (h : ModuleInternalHom Cᴹᵒᵖ m p (mop X)) (g : ModuleInternalHom C n q Y) :
    (T.tensor.obj.toFunctor.obj (m,n) ⟶ T.tensor.obj.toFunctor.obj (p,q)) ≃ₗ[k]
      (𝟙_ C ⟶ X ⊗ Y) := by
  let pres := exists_finite_leftAlgebraPresentation (C := C) (M := M) k
  let A := pres.choose
  let F := pres.choose_spec.choose
  letI : F.toFunctor.Linear k := pres.choose_spec.choose_spec
  letI : F.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  letI (Z : C) : PreservesFiniteColimits (actionLeft N Z) := (actionLeft_exact Z).2
  let U : RelativeDeligneTensorProduct.{v,max z v} (C := C) (M := M) (N := N)
      (P := LeftActionModules N A.X) k :=
    (LeftActionModules.relativeDeligne (N := N) (A := A.X) k).ofRightEquivalence F
  let J := (T.comparison U).functor
  letI : J.Additive := Functor.additive_of_preserves_binary_products _
  let e := BalancedBifunctor.forget.mapIso (T.comparisonTensorIso U)
  let i := μₗIso F.toFunctor (mop Y) p
  exact LinearEquiv.ofBijective (J.mapLinearMap k (X := T.tensor.obj.toFunctor.obj (m,n))
      (Y := T.tensor.obj.toFunctor.obj (p,q))) ⟨J.map_injective, J.map_surjective⟩ ≪≫ₗ
    Linear.homCongr k (e.app (m,n)) (e.app (p,q)) ≪≫ₗ
    LeftActionModules.exteriorHomLinearEquiv k (F.toFunctor.obj m) (F.toFunctor.obj p) g ≪≫ₗ
    Linear.homCongr k (Iso.refl (F.toFunctor.obj m)) i ≪≫ₗ
    (LinearEquiv.ofBijective (F.toFunctor.mapLinearMap k (X := m) (Y := p ⊙ᵣ Y))
      ⟨F.toFunctor.map_injective, F.toFunctor.map_surjective⟩).symm ≪≫ₗ
    ModuleInternalHom.rightHomActLinearEquiv k h Y

end RelativeDeligneTensorProduct

namespace RelativeDeligneTensorProduct

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M] [∀ X : Cᴹᵒᵖ, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight Cᴹᵒᵖ m).Linear k]
  [∀ m : M, PreservesFiniteColimits (actionRight Cᴹᵒᵖ m)]
  {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction C N] [∀ X : C, (actionLeft N X).Linear k]
  [∀ n : N, (actionRight C n).Linear k] [∀ n : N, PreservesFiniteColimits (actionRight C n)]
  {P : Type (max z v)} [Category.{v} P] [Abelian P] [Linear k P]
  (T : RelativeDeligneTensorProduct.{v,max z v} (C := C) (M := M) (N := N) (P := P) k)

/-- Theorem 3.3 (3) with no internal Hom data supplied. The right module
internal Hom represents the functor on the reversed tensor category. -/
theorem exists_exteriorHom_of_rightExact (m p : M) (n q : N) :
    ∃ X Y : C, Nonempty (ModuleInternalHom Cᴹᵒᵖ m p (mop X)) ∧
      Nonempty (ModuleInternalHom C n q Y) ∧
      Nonempty ((T.tensor.obj.toFunctor.obj (m,n) ⟶ T.tensor.obj.toFunctor.obj (p,q)) ≃ₗ[k]
        (𝟙_ C ⟶ X ⊗ Y)) := by
  let := LinearModuleCategory.ofRightExact Cᴹᵒᵖ M k
  let := LinearModuleCategory.ofRightExact C N k
  obtain ⟨X, ⟨h⟩⟩ := ModuleInternalHom.exists_rep (C := Cᴹᵒᵖ) k m p
  obtain ⟨Y, ⟨g⟩⟩ := ModuleInternalHom.exists_rep (C := C) k n q
  exact ⟨X.unmop, Y, ⟨h⟩, ⟨g⟩, ⟨T.exteriorHomLinearEquiv (X := X.unmop) h g⟩⟩

end RelativeDeligneTensorProduct

end CatLib
