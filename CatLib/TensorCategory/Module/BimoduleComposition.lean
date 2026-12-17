/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:11:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleEquivalence
public import CatLib.TensorCategory.Module.BimoduleBaseChange

/-! # Composition and Eilenberg–Watts

The comparison from bimodules to module functors takes
`P ⊗_B Q` to the composite of `− ⊗_A P` followed by `− ⊗_B Q`.
The comparison is the relative tensor associator, also equivariant for
the ambient left action. See EGNO, *Tensor Categories*, §7.11.
-/

@[expose] public section
noncomputable section
namespace CatLib.tensorByBimodule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Bimod.monBicategory endofunctorMonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A B E : Mon C} (P : Bimod A B) (Q : Bimod B E)
local notation "T" => tensorByBimodule
local notation "U" => RightModules.toUnitBimod A

/-- Associativity of the relative tensor at a right module `m` identifies
`(m ⊗_A P) ⊗_B Q` with `m ⊗_A (P ⊗_B Q)`. -/
def compositionApp (m : RightModules A.X) : (T Q).obj ((T P).obj m) ≅ (T (P.tensorBimod Q)).obj m := by
  let a := (RightModules.ofUnitBimod E).mapIso (Bimod.associatorBimod ((U).obj m) P Q)
  exact a

@[reassoc] theorem π_compositionApp (m : RightModules A.X) :
    π P m ▷ Q.X ≫ π Q ((T P).obj m) ≫ (compositionApp P Q m).hom.f =
      (α_ m.A P.X Q.X).hom ≫ m.A ◁ Bimodule.tensorProjection P Q ≫ π (P.tensorBimod Q) m := by
  change _ ≫ coequalizer.π _ _ ≫ coequalizer.desc _ _ = _
  rw [coequalizer.π_desc]
  apply π_tensor_id_preserves_coequalizer_inv_desc

/-- The relative associator is natural in the input right module. -/
def compositionNatIso : T P ⋙ T Q ≅ T (P.tensorBimod Q) :=
  NatIso.ofComponents (compositionApp P Q) fun {m n} f => by
    apply Monad.Algebra.Hom.ext
    have h := Bicategory.associator_naturality_left (B := Mon C) ((U).map f) P Q
    exact congrArg Bimod.Hom.hom h

/-- Relative tensor associativity intertwines the lineators of the two
module functors, so composition agrees with tensoring by `P ⊗_B Q`. -/
def compositionIso : (moduleFunctor P).comp (moduleFunctor Q) ≅ moduleFunctor (P.tensorBimod Q) := by
  let e := compositionNatIso P Q
  have h : IsModuleNatTrans C (F := ((moduleFunctor P).comp (moduleFunctor Q)).toFunctor)
      (G := (moduleFunctor (P.tensorBimod Q)).toFunctor) e.hom := by
    intro X m
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (X ◁ π Q ((T P).obj m))).mp
    let : Epi (π P m ▷ Q.X) := inferInstance
    apply (cancel_epi ((tensorLeft X).map (π P m ▷ Q.X))).mp
    change X ◁ (π P m ▷ Q.X) ≫ X ◁ π Q ((T P).obj m) ≫
      ((underlyingLineator Q ((T P).obj m) X).hom ≫ ((T Q).map (lineator P m X).hom).f) ≫
        (compositionApp P Q (X ⊙ₗ m)).hom.f =
      X ◁ (π P m ▷ Q.X) ≫ X ◁ π Q ((T P).obj m) ≫ (𝟙 X ⊗ₘ (compositionApp P Q m).hom.f) ≫
        (underlyingLineator (P.tensorBimod Q) m X).hom
    have hr := congrArg (fun f => X ◁ f ≫ (underlyingLineator (P.tensorBimod Q) m X).hom) (π_compositionApp P Q m)
    simp only [whiskerLeft_comp, Category.assoc, π_lineator] at hr
    rw [Category.assoc, π_lineator_assoc, π_map_assoc, id_tensorHom, hr]
    rw [show (lineator P m X).hom.f = (underlyingLineator P m X).hom from rfl,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, π_lineator, comp_whiskerRight,
      Category.assoc, π_compositionApp]
    monoidal
  exact ModuleFunctor.isoMk e h (IsModuleNatTrans.inv (F := ((moduleFunctor P).comp (moduleFunctor Q)).toFunctor)
    (G := (moduleFunctor (P.tensorBimod Q)).toFunctor) e h)

variable (A)

/-- The regular bimodule acts by the identity via `m ⊗_A A ≅ m`. -/
def regularApp (m : RightModules A.X) : (T (Bimod.regular A)).obj m ≅ m := by
  let e := (RightModules.ofUnitBimod A).mapIso (Bimod.rightUnitorBimod ((U).obj m))
  exact e

@[reassoc] theorem π_regularApp (m : RightModules A.X) :
    π (Bimod.regular A) m ≫ (regularApp A m).hom.f = m.a := coequalizer.π_desc ..

def regularIso : moduleFunctor (Bimod.regular A) ≅ ModuleFunctor.id C (RightModules A.X) := by
  let R := Bimod.regular A
  let e : T R ≅ 𝟭 _ := NatIso.ofComponents (regularApp A) fun {m n} f => by
    apply Monad.Algebra.Hom.ext
    have h := Bicategory.rightUnitor_naturality (B := Mon C) ((U).map f)
    exact congrArg Bimod.Hom.hom h
  have h : IsModuleNatTrans C (F := (moduleFunctor R).toFunctor)
      (G := (ModuleFunctor.id C (RightModules A.X)).toFunctor) e.hom := by
    intro X m
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (X ◁ π R m)).mp
    change _ ≫ (underlyingLineator R m X).hom ≫ (regularApp A (X ⊙ₗ m)).hom.f =
      _ ≫ (𝟙 X ⊗ₘ (regularApp A m).hom.f) ≫ 𝟙 _
    rw [π_lineator_assoc, π_regularApp, id_tensorHom, Category.comp_id, ← whiskerLeft_comp, π_regularApp]
    change (α_ X m.A A.X).inv ≫ (α_ X m.A A.X).hom ≫ X ◁ m.a = _
    simp
  exact ModuleFunctor.isoMk e h (IsModuleNatTrans.inv (F := (moduleFunctor R).toFunctor)
    (G := (ModuleFunctor.id C (RightModules A.X)).toFunctor) e h)

/-- The endobimodule representation `P ↦ (− ⊗_A P)` is strong monoidal for
composition of module endofunctors in diagrammatic order. -/
instance representationMonoidal : (representation A A).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := (regularIso A).symm
    μIso := compositionIso
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro P Q f R
    apply ModuleFunctor.Hom.ext
    ext m
    have h := Bicategory.associator_naturality_middle (B := Mon C) ((U).obj m) f R
    exact congrArg Bimod.Hom.hom h
  · intro Q R P f
    apply ModuleFunctor.Hom.ext
    ext m
    have h := Bicategory.associator_naturality_right (B := Mon C) ((U).obj m) P f
    exact congrArg Bimod.Hom.hom h
  · intro P Q R
    apply ModuleFunctor.Hom.ext
    ext m
    have h := Bicategory.pentagon (B := Mon C) ((U).obj m) P Q R
    have v := congrArg Bimod.Hom.hom h
    exact v.trans (Category.id_comp _).symm
  · intro P
    apply ModuleFunctor.Hom.ext
    ext m
    let n := (U).obj m
    have h : 𝟙 (n.tensorBimod P) = Bimod.whiskerRight (Bimod.rightUnitorBimod n).inv P ≫
        (Bimod.associatorBimod n (Bimod.regular A) P).hom ≫ Bimod.whiskerLeft n (Bimod.leftUnitorBimod P).hom := by
      erw [Bicategory.triangle (B := Mon C) n P]
      exact (Bicategory.whiskerRightIso (B := Mon C) (Bicategory.rightUnitor n) P).inv_hom_id.symm
    exact congrArg Bimod.Hom.hom h
  · intro P
    apply ModuleFunctor.Hom.ext
    ext m
    let n := (U).obj m
    have h : 𝟙 (n.tensorBimod P) = (Bimod.rightUnitorBimod (n.tensorBimod P)).inv ≫
        (Bimod.associatorBimod n P (Bimod.regular A)).hom ≫ Bimod.whiskerLeft n (Bimod.rightUnitorBimod P).hom := by
      erw [← Bicategory.rightUnitor_comp (B := Mon C) n P]
      exact (Bimod.rightUnitorBimod _).inv_hom_id.symm
    exact congrArg Bimod.Hom.hom h

section Exact
variable (k : Type*) [Field k] {V : Type*} [Category* V] [Abelian V] [Linear k V]
  [MonoidalCategory V] [RigidCategory V] [MonoidalPreadditive V] [MonoidalLinear k V] (R : Mon V)

/-- Eilenberg–Watts is a tensor equivalence
`{}_R V_R ≃ Fun_V(V_R,V_R)` for composition in diagrammatic order. -/
instance exactRepresentationMonoidal : (exactRepresentation k R R).Monoidal :=
  monoidalLift _ (representation R R) _

instance : (bimoduleEquivalence k R R).functor.Monoidal := exactRepresentationMonoidal k R
end Exact

end CatLib.tensorByBimodule
