/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:07:29 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Bicategory
public import CatLib.TwoCategory.Local.SimpleMorphism
public import CatLib.TwoCategory.Local.Gray.Adjunction
public import CatLib.TwoCategory.Semisimple

/-! # Local finite semisimplicity in a Gray monoid

Assume ordinary right modules have finite semisimple hom categories.
Additivity of the forgetful functors implies the same conclusion
for local modules, by comparing the two natural isomorphisms in
Décoppet–Xu, equation (24). No thinness assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Algebra.LocalModule
open CategoryTheory Bicategory RightModule
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {A : B} {S : Algebra G A} {b : Braiding G} {a : S.Braided b}
  [∀ X Y : B, Abelian (X ⟶ Y)] [LocallyAdditive B]
  [∀ X Y : S.Module, Abelian (X ⟶ Y)]
  [∀ X Y : S.Module, ((Module.forget S).mapFunctor X Y).Additive]
  (K : Type*) [Field K] [∀ X Y : S.Module, Linear K (X ⟶ Y)]
  [LocallyFiniteSemisimple K S.Module] (M N : LocalModule a)

include K in
omit [∀ X Y : B, Abelian (X ⟶ Y)] [LocallyAdditive B] [∀ X Y : S.Module, ((Module.forget S).mapFunctor X Y).Additive] in
theorem moduleSemisimple (F : M.base ⟶ N.base) : IsFiniteSemisimple F :=
  LocallyFiniteSemisimple.semisimple (k := K) F

include K in
/-- A local map is detected by the simple right-module maps occurring in it. -/
theorem detected : Local.Detected (maps M N) := by
  let T : (M.base ⟶ N.base) ⥤ (G.obj M.base.obj A ⟶ N.base.obj) :=
    (Module.forget S).mapFunctor M.base N.base ⋙ precomp _ M.base.action.act
  let U : (M.base ⟶ N.base) ⥤ (G.obj M.base.obj A ⟶ N.base.obj) :=
    Holonomy.source M.base.action N.base.action b
  let s : U ≅ T := Holonomy.viaSource M.holonomy
  let t : U ≅ T := Holonomy.viaTarget N.holonomy
  let : T.Additive := by unfold T; infer_instance
  let : U.Additive := CategoryTheory.Functor.additive_of_iso s.symm
  funext F
  exact propext (Local.equal_on_summands s.hom t.hom (moduleSemisimple K M N F))

/-- The hom categories inherit abelian structure by closure under
kernels, cokernels and finite products. -/
@[instance_reducible] def homAbelian : Abelian (M ⟶ N) := by
  let d := detected K M N
  let := d.containsZero
  let := d.subobjects
  let := d.quotients (moduleSemisimple K M N)
  let := d.products
  exact inferInstanceAs (Abelian (maps M N).FullSubcategory)

@[instance_reducible] def homLinear :
    letI := homAbelian K M N
    Linear K (M ⟶ N) := by
  letI := homAbelian K M N
  exact inferInstanceAs (Linear K (maps M N).FullSubcategory)

/-- The local simple 1-cells are the module simples satisfying (24). -/
def simpleEquiv :
    letI := homAbelian K M N
    SimpleClass (M ⟶ N) ≃ {i : SimpleClass (M.base ⟶ N.base) // maps M N i.rep} := by
  let d := detected K M N
  let := d.containsZero
  let := d.subobjects
  let := d.quotients (moduleSemisimple K M N)
  let := d.products
  exact d.simpleEquiv (moduleSemisimple K M N)

theorem homFinite :
    letI := homAbelian K M N
    letI := homLinear K M N
    FiniteAbelianCategory K (M ⟶ N) := by
  let d := detected K M N
  let := d.containsZero
  let := d.subobjects
  let := d.quotients (moduleSemisimple K M N)
  let := d.products
  let := LocallyFiniteSemisimple.finite (k := K) M.base N.base
  exact d.finite (moduleSemisimple K M N) K

theorem semisimple (F : M ⟶ N) :
    letI := homAbelian K M N
    IsFiniteSemisimple F := by
  let d := detected K M N
  let := d.containsZero
  let := d.subobjects
  let := d.quotients (moduleSemisimple K M N)
  let := d.products
  exact d.semisimple (moduleSemisimple K M N) F

/-- Local finite semisimplicity of the actual Gray bicategory
follows from that of ordinary right modules with additive forgetful functors. -/
theorem locallyFiniteSemisimple :
    letI := homAbelian (a := a) K
    letI := homLinear (a := a) K
    LocallyFiniteSemisimple K (LocalModule a) := by
  let := homAbelian (a := a) K
  let := homLinear (a := a) K
  exact {
    whiskerLeft_add := fun _ _ _ _ _ => ObjectProperty.hom_ext _ (LocallyAdditive.whiskerLeft_add _ _ _)
    add_whiskerRight := fun _ _ _ => ObjectProperty.hom_ext _ (LocallyAdditive.add_whiskerRight _ _ _)
    whiskerLeft_smul := fun _ _ _ _ _ => ObjectProperty.hom_ext _ (LocallyLinear.whiskerLeft_smul _ _ _)
    smul_whiskerRight := fun _ _ _ => ObjectProperty.hom_ext _ (LocallyLinear.smul_whiskerRight _ _ _)
    homSemisimple := fun M N => by
      have := homFinite K M N
      exact Linear.IsFiniteSemisimple.of_finiteAbelian K (M ⟶ N) (semisimple K M N) }

/-- In particular, simplicity of the identity can be checked after
forgetting locality. -/
theorem simpleObject_iff :
    letI := homAbelian (a := a) K
    SimpleObject M ↔ SimpleObject M.base := by
  let d := detected K M M
  let := d.containsZero
  let := d.subobjects
  let := d.quotients (moduleSemisimple K M M)
  let := d.products
  exact Local.simple_iff (maps M M) (𝟙 M)

/-- Endomorphisms of a local module form an ordinary multifusion
category under composition if right module maps admit adjoints. -/
@[instance_reducible] def localEnd [HasAdjoints S.Module] :
    MultifusionCategory K (M ⟶ M) := by
  letI := homAbelian (a := a) K
  letI := homLinear (a := a) K
  letI := locallyFiniteSemisimple (a := a) K
  exact endMultifusion K M

/-- A simple underlying module gives fusion endomorphisms over an
algebraically closed field. -/
@[instance_reducible] def localEndFusion [HasAdjoints S.Module] [IsAlgClosed K]
    [SimpleObject M.base] : FusionCategory K (M ⟶ M) := by
  letI := homAbelian (a := a) K
  letI := homLinear (a := a) K
  letI := locallyFiniteSemisimple (a := a) K
  letI : SimpleObject M := (simpleObject_iff K M).mpr inferInstance
  exact endFusion K M

end CatLib.TwoCategory.Gray.Algebra.LocalModule
