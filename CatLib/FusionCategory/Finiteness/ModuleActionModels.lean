/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:11:01 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleComparison
public import CatLib.FusionCategory.Finiteness.Functors
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! # Realizing module actions on a fixed linear category

An equivalence `E : M ≌ P` realizes the action on `M` by a tensor functor
`C ⥤ Rexₖ(P,P)`. When `C` and `P` are split finite semisimple, the numbers
`dimₖ Hom(t, L(Xᵢ)(s))` determine the underlying functor up to isomorphism.
A *monoidal* isomorphism gives an equivalence of the module categories.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [MultifusionCategory k C]
  {M N P : Type*} [Category* M] [Category* N] [Category* P]
  [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M k] [LinearModuleCategory C N k]
  (E : M ≌ P) [E.functor.Linear k]

/-- Conjugate `L_M(X)` along a linear equivalence `E : M ≌ P` and record
right exactness and linearity in the target. -/
def transport : C ⥤ (endofunctors k P).FullSubcategory :=
  (endofunctors k P).lift (curriedActionMop C M ⋙ conjugate E) fun X => by
    let : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
    exact ⟨inferInstanceAs (PreservesFiniteColimits ((E.inverse ⋙ actionLeft M X) ⋙ E.functor)),
      inferInstanceAs (((E.inverse ⋙ actionLeft M X) ⋙ E.functor).Linear k)⟩

instance : (transport k C E).Monoidal := monoidalLift _ _ _

instance : (transport k C E).Additive where
  map_add {X Y} {f g} := by
    apply ObjectProperty.hom_ext
    apply Quiver.Hom.unmop_inj
    ext p
    let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
    let : (actionRight C (E.inverse.obj p)).Additive := Functor.additive_of_preserves_binary_products _
    exact ((actionRight C (E.inverse.obj p)) ⋙ E.functor).map_add (f := f) (g := g)

instance : (transport k C E).Linear k where
  map_smul {X Y} f r := by
    apply ObjectProperty.hom_ext
    apply Quiver.Hom.unmop_inj
    ext p
    exact ((actionRight C (E.inverse.obj p)) ⋙ E.functor).map_smul r f

variable {C}

/-- A monoidal isomorphism of the transported actions is a certificate
of module equivalence `M ≃_C N`. -/
def moduleEquivalenceOfTransportIso (F : N ≌ P) [F.functor.Linear k]
    (e : transport k C E ≅ transport k C F) [e.hom.IsMonoidal] :
    ModuleEquivalence C M N := by
  let a : curriedActionMop C M ⋙ conjugate E ≅ curriedActionMop C N ⋙ conjugate F :=
    Functor.isoWhiskerRight e (endofunctors k P).ι
  letI : a.hom.IsMonoidal :=
    { unit := congrArg (endofunctors k P).ι.map (NatTrans.IsMonoidal.unit (τ := e.hom))
      tensor := fun X Y => congrArg (endofunctors k P).ι.map (NatTrans.IsMonoidal.tensor (τ := e.hom) X Y) }
  exact moduleEquivalenceOfIso E F a

variable (P) [LocallyFinite k P] [Finite (SimpleClass P)]
  (ss : ∀ p : P, IsFiniteSemisimple p)

/-- The table of a linear family of endofunctors, computed on simple
objects in both variables. -/
def table (T : C ⥤ (endofunctors k P).FullSubcategory)
    (i : SimpleClass C) (s t : SimpleClass P) : ℕ :=
  Module.finrank k (t.rep ⟶ (T.obj i.rep).obj.unmop.obj s.rep)

/-- Equality of the simple tables gives an isomorphism natural in *both*
variables. No coherence of this isomorphism with tensorators is asserted. -/
def isoOfTable (T U : C ⥤ (endofunctors k P).FullSubcategory) [T.Linear k] [U.Linear k]
    [T.Additive] [U.Additive] (h : ∀ i s t, table k P T i s t = table k P U i s t) : T ≅ U := by
  let : (unmopFunctor (P ⥤ P)).IsEquivalence :=
    inferInstanceAs (mopEquiv (P ⥤ P)).inverse.IsEquivalence
  let H := (endofunctors k P).ι ⋙ unmopFunctor _
  apply Functor.fullyFaithfulCancelRight H
  apply Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k))
  intro i
  let A := (T.obj i.rep).obj.unmop
  let B := (U.obj i.rep).obj.unmop
  let : PreservesFiniteColimits A := (T.obj i.rep).property.1
  let : PreservesFiniteColimits B := (U.obj i.rep).property.1
  let : A.Linear k := (T.obj i.rep).property.2
  let : B.Linear k := (U.obj i.rep).property.2
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts A
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts B
  let := A.additive_of_preservesBinaryBiproducts
  let := B.additive_of_preservesBinaryBiproducts
  exact Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed P k) ss A B fun s =>
    IsFiniteSemisimple.isoOfHomDimensions k (ss _) (ss _) (h i s)

variable {P}

omit [IsAlgClosed k] [LocallyFinite k P] [Finite (SimpleClass P)] in
/-- An equivalence matching chosen simple representatives transports the
matrix entries without changing their multiplicities. -/
theorem table_transport (i : SimpleClass C) (s t : SimpleClass M)
    (p q : SimpleClass P) (ds : p.rep ≅ E.functor.obj s.rep) (dt : q.rep ≅ E.functor.obj t.rep) :
    table k P (transport k C E) i p q = Module.finrank k (t.rep ⟶ i.rep ⊙ₗ s.rep) := by
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let H := LinearEquiv.ofBijective (E.functor.mapLinearMap k (X := t.rep) (Y := i.rep ⊙ₗ s.rep))
    ⟨E.functor.map_injective, E.functor.map_surjective⟩
  let d := E.inverse.mapIso ds ≪≫ (E.unitIso.app _).symm
  exact (Linear.homCongr k dt (E.functor.mapIso ((actionLeft M i.rep).mapIso d))).finrank_eq.trans
    H.finrank_eq.symm

end CatLib.LinearAction

namespace CatLib.LinearAction
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] endofunctorMonoidalCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {I : Type u} [Finite I]
  {C : Type*} [Category* C] [MultifusionCategory k C]
  {M N : Type*} [Category.{u} M] [Category.{u} N] [Abelian M] [Abelian N]
  [Linear k M] [Linear k N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M k] [LinearModuleCategory C N k]

variable (k C)

/-- Put an action with simple labels `I` on the common category of
`I`-graded vector spaces via `m ↦ (Hom(Sᵢ,m))ᵢ`. -/
def model (s : I ≃ SimpleClass M) (ss : ∀ m : M, IsFiniteSemisimple m) :
    C ⥤ (endofunctors k (GradedVec k I)).FullSubcategory :=
  let E := SimpleClass.gradedEquivalence s (split_of_isAlgClosed M k) ss
  letI : E.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities s).Linear k)
  transport k C E

variable (s : I ≃ SimpleClass M) (ss : ∀ m : M, IsFiniteSemisimple m)

instance : (model k C s ss).Monoidal := by unfold model; infer_instance
instance : (model k C s ss).Additive := by unfold model; infer_instance
instance : (model k C s ss).Linear k := by unfold model; infer_instance

omit [Finite I] in
/-- The labels of the homogeneous lines give exactly the chosen table
of the original action, `[Xᵢ ⊙ Sₐ : S_b]`. -/
theorem table_model (i : SimpleClass C) (a b : I) :
    table k _ (model k C s ss) i (GradedVec.simpleClassEquiv k a) (GradedVec.simpleClassEquiv k b) =
      Module.finrank k ((s b).rep ⟶ i.rep ⊙ₗ (s a).rep) := by
  let E := SimpleClass.gradedEquivalence s (split_of_isAlgClosed M k) ss
  let : E.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities s).Linear k)
  let e (x : I) : (GradedVec.simpleClassEquiv k x).rep ≅ E.functor.obj (s x).rep :=
    SimpleClass.repOfIso (GradedVec.line k x) ≪≫
      (SimpleClass.multiplicitiesRepIso s (split_of_isAlgClosed M k) x).symm
  exact table_transport k E i (s a) (s b) _ _ (e a) (e b)

variable {C} (t : I ≃ SimpleClass N) (st : ∀ n : N, IsFiniteSemisimple n)

/-- Actions with the same table have isomorphic underlying linear functors
`C ⥤ Rexₖ(Vec_I,Vec_I)`, with no choice of a compatible tensorator required. -/
def modelIso (h : ∀ (i : SimpleClass C) (a b : I),
    Module.finrank k ((s b).rep ⟶ i.rep ⊙ₗ (s a).rep) =
    Module.finrank k ((t b).rep ⟶ i.rep ⊙ₗ (t a).rep)) :
    model k C s ss ≅ model k C t st := by
  apply isoOfTable k _ (GradedVec.semisimple k)
  intro i p q
  obtain ⟨a, rfl⟩ := (GradedVec.simpleClassEquiv k).surjective p
  obtain ⟨b, rfl⟩ := (GradedVec.simpleClassEquiv k).surjective q
  rw [table_model, table_model, h]

/-- Monoidally isomorphic models give equivalent *original* module categories. -/
def moduleEquivalenceOfModelIso (e : model k C s ss ≅ model k C t st) [e.hom.IsMonoidal] :
    ModuleEquivalence C M N := by
  let E := SimpleClass.gradedEquivalence s (split_of_isAlgClosed M k) ss
  let F := SimpleClass.gradedEquivalence t (split_of_isAlgClosed N k) st
  letI : E.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities s).Linear k)
  letI : F.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities t).Linear k)
  exact moduleEquivalenceOfTransportIso k E F e

end CatLib.LinearAction
