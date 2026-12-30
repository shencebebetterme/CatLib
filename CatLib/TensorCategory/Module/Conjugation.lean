/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:08:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.Precomposition
public import CatLib.TensorCategory.Module.DualLinear

/-! # Changing presentations of module functors

A module equivalence `T : M ≃ N` transports a module endofunctor by
`F ↦ T F T⁻¹`. The equivariant unit and counit of `T` cancel the
adjacent quasi-inverses in this tensor equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M N P Q : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [Category* P] [Category* Q] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalLeftAction C P] [MonoidalLeftAction C Q]

/-- Postcomposition acts on a transformation `a` by `G(a_m)`. -/
def postcompose (G : ModuleFunctor C N P) (M : Type*) [Category* M] [MonoidalLeftAction C M] :
    ModuleFunctor C M N ⥤ ModuleFunctor C M P where
  obj F := F.comp G
  map a := whiskerRight a G
  map_id _ := Hom.ext (Functor.whiskerRight_id _)
  map_comp a b := Hom.ext (Functor.whiskerRight_comp a.hom b.hom _)

@[simp] theorem comp_app {F G H : ModuleFunctor C M N} (a : F ⟶ G) (b : G ⟶ H) (m : M) :
    (a ≫ b).hom.app m = a.hom.app m ≫ b.hom.app m := rfl

/-- Parenthesizing a composite differently leaves its lineator unchanged. -/
def compAssoc (F : ModuleFunctor C M N) (G : ModuleFunctor C N P) (H : ModuleFunctor C P Q) :
    (F.comp G).comp H ≅ F.comp (G.comp H) :=
  isoMk (F := (F.comp G).comp H) (G := F.comp (G.comp H)) (Functor.associator F.toFunctor G.toFunctor H.toFunctor)
    (by intro X m; simp only [comp_lineator]; dsimp [comp]; simp)
    (by intro X m; simp only [comp_lineator]; dsimp [comp]; simp)

/-- Composing `F` with the identity module functor on the source gives `F`. -/
def idComp (F : ModuleFunctor C M N) : (id C M).comp F ≅ F :=
  isoMk (F := (id C M).comp F) (G := F) (Functor.leftUnitor F.toFunctor)
    (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp)
    (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp)

/-- Composing `F` with the identity module functor on the target gives `F`. -/
def compId (F : ModuleFunctor C M N) : F.comp (id C N) ≅ F :=
  isoMk (F := F.comp (id C N)) (G := F) (Functor.rightUnitor F.toFunctor)
    (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp)
    (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp)

/-- If `FG ≅ Id`, remove the two functors from the source of `H`. -/
def cancelSource (F : ModuleFunctor C M N) (G : ModuleFunctor C N M) (i : F.comp G ≅ id C M)
    (H : ModuleFunctor C M P) : F.comp (G.comp H) ≅ H :=
  (compAssoc F G H).symm ≪≫ (postcompose H M).mapIso i ≪≫ idComp H

/-- If `FG ≅ Id`, remove the two functors from the target of `H`. -/
def cancelTarget (F : ModuleFunctor C M N) (G : ModuleFunctor C N M) (i : F.comp G ≅ id C M)
    (H : ModuleFunctor C P M) : (H.comp F).comp G ≅ H :=
  compAssoc H F G ≪≫ (precompose H M).mapIso i ≪≫ compId H

@[simp] theorem cancelSource_hom_app (F : ModuleFunctor C M N) (G : ModuleFunctor C N M)
    (i : F.comp G ≅ id C M) (H : ModuleFunctor C M P) (m : M) :
    (cancelSource F G i H).hom.hom.app m = H.toFunctor.map (i.hom.hom.app m) := by
  change 𝟙 _ ≫ H.toFunctor.map _ ≫ 𝟙 _ = _
  simp

@[simp] theorem cancelSource_inv_app (F : ModuleFunctor C M N) (G : ModuleFunctor C N M)
    (i : F.comp G ≅ id C M) (H : ModuleFunctor C M P) (m : M) :
    (cancelSource F G i H).inv.hom.app m = H.toFunctor.map (i.inv.hom.app m) := by
  change (𝟙 _ ≫ H.toFunctor.map _) ≫ 𝟙 _ = _
  simp

@[simp] theorem cancelTarget_hom_app (F : ModuleFunctor C M N) (G : ModuleFunctor C N M)
    (i : F.comp G ≅ id C M) (H : ModuleFunctor C P M) (m : P) :
    (cancelTarget F G i H).hom.hom.app m = i.hom.hom.app (H.toFunctor.obj m) := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem cancelTarget_inv_app (F : ModuleFunctor C M N) (G : ModuleFunctor C N M)
    (i : F.comp G ≅ id C M) (H : ModuleFunctor C P M) (m : P) :
    (cancelTarget F G i H).inv.hom.app m = i.inv.hom.app (H.toFunctor.obj m) := by
  change (𝟙 _ ≫ _) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- Equivalence of module categories in the source induces an equivalence
on module functor categories by precomposition. -/
def congrSource (T : ModuleEquivalence C M N) : ModuleFunctor C M P ≌ ModuleFunctor C N P :=
  CategoryTheory.Equivalence.mk (precompose T.inverse.toModuleFunctor P) (precompose T.toModuleFunctor P)
    (NatIso.ofComponents (fun H => (cancelSource _ _ T.unitIso.symm H).symm) (by
      intro H K a
      apply Hom.ext
      ext m
      simp only [comp_app, Iso.symm_hom, cancelSource_inv_app]
      exact (a.hom.naturality (T.toFunctor.asEquivalence.unitIso.hom.app m)).symm))
    (NatIso.ofComponents (fun H => cancelSource _ _ T.counitIso H) (by
      intro H K a
      apply Hom.ext
      ext n
      simp only [comp_app, cancelSource_hom_app]
      exact (a.hom.naturality (T.toFunctor.asEquivalence.counitIso.hom.app n)).symm))

/-- Equivalence of module categories in the target induces an equivalence
on module functor categories by postcomposition. -/
def congrTarget (T : ModuleEquivalence C M N) : ModuleFunctor C P M ≌ ModuleFunctor C P N :=
  CategoryTheory.Equivalence.mk (postcompose T.toModuleFunctor P) (postcompose T.inverse.toModuleFunctor P)
    (NatIso.ofComponents (fun H => (cancelTarget _ _ T.unitIso.symm H).symm) (by
      intro H K a
      apply Hom.ext
      ext m
      simp only [comp_app, Iso.symm_hom, cancelTarget_inv_app]
      exact T.toFunctor.asEquivalence.unitIso.hom.naturality (a.hom.app m)))
    (NatIso.ofComponents (fun H => cancelTarget _ _ T.counitIso H) (by
      intro H K a
      apply Hom.ext
      ext m
      simp only [comp_app, cancelTarget_hom_app]
      exact T.toFunctor.asEquivalence.counitIso.hom.naturality (a.hom.app m)))

variable (S : ModuleEquivalence C M N) (T : ModuleEquivalence C P Q)

/-- Transport changes both module-category presentations,
`F ↦ T ∘ F ∘ S⁻¹`. -/
def congr : ModuleFunctor C M P ≌ ModuleFunctor C N Q :=
  (congrSource S).trans (congrTarget T)

section Linear
variable [Preadditive P] [Preadditive Q]
  [∀ X : C, (actionLeft P X).Additive] [∀ X : C, (actionLeft Q X).Additive]

instance congrAdditive [T.toFunctor.Additive] : (congr S T).functor.Additive where
  map_add {_ _} {f g} := by
    apply Hom.ext
    ext n
    exact T.toFunctor.map_add (f := f.hom.app (S.inverse.toFunctor.obj n))
      (g := g.hom.app (S.inverse.toFunctor.obj n))

variable {k : Type*} [Semiring k] [Linear k P] [Linear k Q]
  [∀ X : C, (actionLeft P X).Linear k] [∀ X : C, (actionLeft Q X).Linear k]

instance congrLinear [T.toFunctor.Linear k] : (congr S T).functor.Linear k where
  map_smul f r := by
    apply Hom.ext
    ext n
    exact T.toFunctor.map_smul r (f.hom.app (S.inverse.toFunctor.obj n))

end Linear

section End
variable (T : ModuleEquivalence C M N)
local notation "W" => CategoryTheory.Equivalence.functor (congr T T)
local notation "U" => T.inverse.toModuleFunctor

/-- Transport of the identity endofunctor is identified with the identity
by the counit `T T⁻¹ ≅ Id_N`. -/
def conjugationUnitIso : id C N ≅ (W).obj (id C M) :=
  T.counitIso.symm ≪≫ (postcompose T.toModuleFunctor N).mapIso (compId U).symm

/-- Composition of transported endofunctors cancels the middle `T⁻¹T`
by the inverse unit of the module equivalence. -/
def conjugationTensorIso (F G : ModuleFunctor C M M) :
    ((W).obj F).comp ((W).obj G) ≅ (W).obj (F.comp G) :=
  (compAssoc ((W).obj F) ((U).comp G) T.toModuleFunctor).symm ≪≫
    (postcompose T.toModuleFunctor N).mapIso
      ((compAssoc ((W).obj F) U G).symm ≪≫
        (postcompose G N).mapIso (cancelTarget T.toModuleFunctor U T.unitIso.symm ((U).comp F)) ≪≫
        compAssoc U F G)

@[simp] theorem conjugationUnitIso_app (n : N) :
    (conjugationUnitIso T).hom.hom.app n = T.toFunctor.asEquivalence.counitIso.inv.app n := by
  change _ ≫ T.toFunctor.map (𝟙 _) = _
  rw [T.toFunctor.map_id, Category.comp_id]
  rfl

@[simp] theorem conjugationTensorIso_app (F G : ModuleFunctor C M M) (n : N) :
    (conjugationTensorIso T F G).hom.hom.app n =
      T.toFunctor.map (G.toFunctor.map (T.toFunctor.asEquivalence.unitIso.inv.app
        (F.toFunctor.obj (T.inverse.toFunctor.obj n)))) := by
  change 𝟙 _ ≫ T.toFunctor.map (𝟙 _ ≫
    G.toFunctor.map ((cancelTarget T.toModuleFunctor U T.unitIso.symm ((U).comp F)).hom.hom.app n) ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.id_comp, Category.comp_id, cancelTarget_hom_app]
  rfl
@[simp] theorem conjugation_map_app {F G : ModuleFunctor C M M} (f : F ⟶ G) (n : N) :
    ((W).map f).hom.app n = T.toFunctor.map (f.hom.app (T.inverse.toFunctor.obj n)) := rfl

@[simp] theorem whiskerLeft_app (F : ModuleFunctor C M N) {G H : ModuleFunctor C N P}
    (a : G ⟶ H) (m : M) : (whiskerLeft F a).hom.app m = a.hom.app (F.toFunctor.obj m) := rfl

@[simp] theorem whiskerRight_app {F G : ModuleFunctor C M N} (a : F ⟶ G)
    (H : ModuleFunctor C N P) (m : M) : (whiskerRight a H).hom.app m = H.toFunctor.map (a.hom.app m) := rfl

theorem leftWhisker_app (F : ModuleFunctor C M M) {G H : ModuleFunctor C M M}
    (a : G ⟶ H) (m : M) : (F ◁ a).hom.app m = a.hom.app (F.toFunctor.obj m) := rfl

theorem rightWhisker_app {F G : ModuleFunctor C M M} (a : F ⟶ G)
    (H : ModuleFunctor C M M) (m : M) : (a ▷ H).hom.app m = H.toFunctor.map (a.hom.app m) := rfl

theorem conj_obj_map (F : ModuleFunctor C M M) {n n' : N} (f : n ⟶ n') :
    ((W).obj F).toFunctor.map f = T.toFunctor.map (F.toFunctor.map (T.inverse.toFunctor.map f)) := rfl

/-- Conjugation preserves composition monoidally. Its associativity is
naturality of `T⁻¹T ≅ Id` at the middle cancellation map. -/
instance conjugationMonoidal : (W).Monoidal := by
  let e := T.toFunctor.asEquivalence
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := conjugationUnitIso T
    μIso := conjugationTensorIso T
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro F G a H
    apply Hom.ext
    ext n
    simp only [comp_app, rightWhisker_app, conjugation_map_app, conjugationTensorIso_app, conj_obj_map,
      ← T.toFunctor.map_comp, ← H.toFunctor.map_comp]
    exact congrArg (fun f => T.toFunctor.map (H.toFunctor.map f))
      (e.unitIso.inv.naturality (a.hom.app (T.inverse.toFunctor.obj n)))
  · intro F G H a
    apply Hom.ext
    ext n
    simp only [comp_app, leftWhisker_app, conjugation_map_app, conjugationTensorIso_app,
      ← T.toFunctor.map_comp]
    exact congrArg T.toFunctor.map (a.hom.naturality (e.unitIso.inv.app
      (H.toFunctor.obj (T.inverse.toFunctor.obj n)))).symm
  · intro F G H
    apply Hom.ext
    ext n
    simp only [comp_app, rightWhisker_app, leftWhisker_app, conjugation_map_app, conjugationTensorIso_app,
      conj_obj_map]
    change T.toFunctor.map (H.toFunctor.map (e.inverse.map (T.toFunctor.map (G.toFunctor.map _)))) ≫
      T.toFunctor.map (H.toFunctor.map _) ≫ T.toFunctor.map (𝟙 _) =
      𝟙 _ ≫ T.toFunctor.map (H.toFunctor.map _) ≫ T.toFunctor.map (H.toFunctor.map (G.toFunctor.map _))
    rw [T.toFunctor.map_id, Category.comp_id, Category.id_comp, ← T.toFunctor.map_comp,
      ← T.toFunctor.map_comp, ← H.toFunctor.map_comp, ← H.toFunctor.map_comp]
    exact congrArg (fun f => T.toFunctor.map (H.toFunctor.map f)) (e.unitIso.inv.naturality _)
  · intro F
    apply Hom.ext
    ext n
    simp only [comp_app, rightWhisker_app, conjugation_map_app, conjugationTensorIso_app,
      conjugationUnitIso_app, conj_obj_map]
    change 𝟙 _ = T.toFunctor.map (F.toFunctor.map (e.inverse.map (e.counitIso.inv.app n))) ≫
      T.toFunctor.map (F.toFunctor.map (e.unitIso.inv.app (e.inverse.obj n))) ≫ T.toFunctor.map (𝟙 _)
    rw [T.toFunctor.map_id, Category.comp_id, ← T.toFunctor.map_comp, ← F.toFunctor.map_comp]
    simp [e]
  · intro F
    apply Hom.ext
    ext n
    simp only [comp_app, leftWhisker_app, conjugation_map_app, conjugationTensorIso_app,
      conjugationUnitIso_app]
    change 𝟙 _ = e.counitIso.inv.app (e.functor.obj _) ≫ e.functor.map (e.unitIso.inv.app _) ≫ e.functor.map (𝟙 _)
    simp

end End

section Exact
open Limits
variable (k : Type*) [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
  [Linear k M] [Linear k N] [Linear k P] [Linear k Q] [S.toFunctor.Linear k] [T.toFunctor.Linear k]

theorem equiv_rightExactLinear (S : ModuleEquivalence C M N) [S.toFunctor.Linear k] :
    rightExactLinear k M N S.toFunctor := ⟨inferInstanceAs (PreservesFiniteColimits S.toFunctor), inferInstance⟩

theorem inverse_rightExactLinear (S : ModuleEquivalence C M N) [S.toFunctor.Linear k] :
    rightExactLinear k N M S.inverse.toFunctor := by
  let : S.toFunctor.asEquivalence.functor.Linear k := inferInstanceAs (S.toFunctor.Linear k)
  exact ⟨inferInstanceAs (PreservesFiniteColimits S.toFunctor.asEquivalence.inverse),
    inferInstanceAs (S.toFunctor.asEquivalence.inverse.Linear k)⟩

/-- Transport along linear module equivalences restricts to the right-exact
linear functors and all their equivariant transformations. -/
def congrExact : RightExactModuleFunctor C M P k ≌ RightExactModuleFunctor C N Q k := by
  let e := congr S T
  let F := (rightExactModuleFunctor C N Q k).lift ((rightExactModuleFunctor C M P k).ι ⋙ e.functor) (fun H =>
    rightExactLinear_comp k Q (rightExactLinear_comp k P (inverse_rightExactLinear k S) H.property) (equiv_rightExactLinear k T))
  let G := (rightExactModuleFunctor C M P k).lift ((rightExactModuleFunctor C N Q k).ι ⋙ e.inverse) (fun H =>
    rightExactLinear_comp k P (equiv_rightExactLinear k S) (rightExactLinear_comp k P H.property (inverse_rightExactLinear k T)))
  exact CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (e.unitIso.app H.obj))
      (fun a => ObjectProperty.hom_ext _ (e.unitIso.hom.naturality a.hom)))
    (NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (e.counitIso.app H.obj))
      (fun a => ObjectProperty.hom_ext _ (e.counitIso.hom.naturality a.hom)))

instance congrExactAdditive [∀ X : C, (actionLeft P X).Additive] [∀ X : C, (actionLeft Q X).Additive] :
    (congrExact S T k).functor.Additive where
  map_add {_ _} {f g} := by
    let : T.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
    exact ObjectProperty.hom_ext _ ((congr S T).functor.map_add (f := f.hom) (g := g.hom))

/-- A linear change of presentations preserves scalar multiples of
equivariant transformations, componentwise. -/
instance congrExactLinear [∀ X : C, (actionLeft P X).Additive] [∀ X : C, (actionLeft Q X).Additive]
    [∀ X : C, (actionLeft P X).Linear k] [∀ X : C, (actionLeft Q X).Linear k] :
    (congrExact S T k).functor.Linear k where
  map_smul f r := ObjectProperty.hom_ext _ ((congr S T).functor.map_smul r f.hom)

/-- Conjugation of right-exact linear endofunctors preserves the tensor
product `F ⊗ G = G ∘ F`. -/
instance congrExactMonoidal : (congrExact S S k).functor.Monoidal := by
  let F := (congr S S).functor
  letI : F.Monoidal := conjugationMonoidal S
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso F)
    μIso := fun X Y => ObjectProperty.isoMk _ (Functor.Monoidal.μIso F X.obj Y.obj)
    μIso_hom_natural_left := fun f Y => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_left F f.hom Y.obj)
    μIso_hom_natural_right := fun X f => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_right F X.obj f.hom)
    associativity := fun X Y Z => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.associativity F X.obj Y.obj Z.obj)
    left_unitality := fun X => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality F X.obj)
    right_unitality := fun X => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.right_unitality F X.obj) }
end Exact

end CatLib.ModuleFunctor
