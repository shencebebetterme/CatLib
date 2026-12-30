/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:40:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.ComponentEquivalence
public import CatLib.TensorCategory.Module.RestrictTransformations

/-! # Transformations between module equivalences with different orbit maps

Two equivalences may place a source component in different target
components. A transformation must vanish there, by orthogonality.
On the orbits where the two maps agree the restrictions are independent,
even when there are infinitely many such orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M N : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] [Linear k M] [LinearModuleCategory C M k]
    [Category* N] [Abelian N] [MonoidalLeftAction C N] [Linear k N] [LinearModuleCategory C N k]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
    (E F : ModuleEquivalence C M N)

/-- No morphism can connect the two images of a component when their
target labels differ. Only membership of the source object is required. -/
theorem zero_of_orbit_ne {i : ActionOrbit k hM}
    (ne : E.orbitEquiv k hM hN i ≠ F.orbitEquiv k hM hN i)
    {m : M} (hm : actionComponent k hM i m) (f : E.toFunctor.obj m ⟶ F.toFunctor.obj m) :
    f = 0 :=
  (actionComponent.directSum k hN).orthogonal ne
    ((E.actionComponent_iff k hM hN i m).mpr hm)
    ((F.actionComponent_iff k hM hN i m).mpr hm) f

/-- The source orbits which both equivalences send to the same target orbit. -/
abbrev MatchingOrbits := {i : ActionOrbit k hM // E.orbitEquiv k hM hN i = F.orbitEquiv k hM hN i}

local notation "P" => actionComponent k hM
local notation "p" => actionComponent.stable k hM
local notation "q" => actionComponent.stable k hN
local notation "J" => MatchingOrbits k hM hN E F

/-- Restriction to the matching components is a linear isomorphism on transformations. -/
def matchingHomEquiv :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    letI := fun i => actionComponent.linearModuleCategory k hN i
    (E.toModuleFunctor ⟶ F.toModuleFunctor) ≃ₗ[k]
      (∀ i : J, (E.componentEquivalence k hM hN i.property).toModuleFunctor ⟶
        (F.componentEquivalence k hM hN (o := i.val) rfl).toModuleFunctor) := by
  letI := fun i => fullSubcategoryAction _ (p i)
  letI := fun i => fullSubcategoryAction _ (q i)
  letI : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  letI : F.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  letI := fun i => actionComponent.linearModuleCategory k hN i
  let A := (actionComponent.directSum k hM).restrictHomEquivOn
    (fun i : J => i.val) (fun i => q (F.orbitEquiv k hM hN i.val))
    E.toModuleFunctor F.toModuleFunctor
    (fun i m => i.property ▸ (E.actionComponent_iff k hM hN i.val m.obj).mpr m.property)
    (fun i m => (F.actionComponent_iff k hM hN i.val m.obj).mpr m.property)
    Subtype.val_injective (fun i hi m f =>
      zero_of_orbit_ne k hM hN E F (fun e => hi ⟨⟨i, e⟩, rfl⟩) m.property f)
  exact {
    __ := A
    map_add' a b := funext fun i =>
      ModuleFunctor.Hom.ext (NatTrans.ext (funext fun m => ObjectProperty.hom_ext _ rfl))
    map_smul' r a := funext fun i =>
      ModuleFunctor.Hom.ext (NatTrans.ext (funext fun m => ObjectProperty.hom_ext _ rfl)) }

/-- The transformation on a matching component has the original components. -/
theorem matchingHomEquiv_app (a : E.toModuleFunctor ⟶ F.toModuleFunctor)
    (i : J) (m : (P i.val).FullSubcategory) :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    ((matchingHomEquiv k hM hN E F a i).hom.app m).hom = a.hom.app m.obj := rfl

/-- Disjoint orbit maps force orthogonality of the equivalences themselves. -/
theorem subsingleton_hom_of_disjoint
    (ne : ∀ i, E.orbitEquiv k hM hN i ≠ F.orbitEquiv k hM hN i) :
    Subsingleton (E.toModuleFunctor ⟶ F.toModuleFunctor) := by
  constructor
  intro a b
  let := fun i => fullSubcategoryAction _ (p i)
  let := fun i => fullSubcategoryAction _ (q i)
  let := fun i => actionComponent.linearModuleCategory k hN i
  apply (matchingHomEquiv k hM hN E F).injective
  funext i
  exact (ne i.val i.property).elim

/-- A composite is zero if no source orbit maps to a common target through
all three equivalences. Pairwise coincidences alone do not suffice. -/
theorem comp_eq_zero_of_no_common_orbit (G : ModuleEquivalence C M N)
    (h : ∀ i, E.orbitEquiv k hM hN i = G.orbitEquiv k hM hN i →
      E.orbitEquiv k hM hN i ≠ F.orbitEquiv k hM hN i)
    (a : E.toModuleFunctor ⟶ F.toModuleFunctor)
    (b : F.toModuleFunctor ⟶ G.toModuleFunctor) : a ≫ b = 0 := by
  let := fun i => fullSubcategoryAction _ (p i)
  let := fun i => fullSubcategoryAction _ (q i)
  let := fun i => actionComponent.linearModuleCategory k hN i
  apply (matchingHomEquiv k hM hN E G).injective
  funext i
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext m
  apply ObjectProperty.hom_ext
  change a.hom.app m.obj ≫ b.hom.app m.obj = 0
  rw [zero_of_orbit_ne k hM hN E F (h i.val i.property) m.property (a.hom.app m.obj),
    Limits.zero_comp]

end CatLib.ModuleEquivalence
