/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:40:45 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MixedAction
public import CatLib.TensorCategory.Module.ActionAlong
public import CatLib.TensorCategory.RelativeSequence.Duality

/-! # Realizing the dual action and its translations -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M W : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {E : Type*} [Category.{v} E] [FiniteTensorCategory k E]
    (d : DualModel k B W E)
    {L Q U : Type*} [Category.{v} L] [Category.{v} Q] [Category.{v} U]
    [Abelian L] [Linear k L]
    [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (V : DeligneTensorProduct.{v,max (v+1) l} k L M W)
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)
    (a : DualModel k A M Q)

local notation "R" => RightExactModuleFunctor A M W k

/-- The mixed functor equivalence on exterior products. Its two
conditions specify the slice and precomposition by the A-dual. -/
def ExteriorModel : Prop :=
  letI := RestrictAction.action i W
  letI := RestrictAction.linearOfTensorFunctor i W k
  ∃ e : U ≌ R, e.functor.Linear k ∧
    (∀ x : L, Nonempty ((Prod.sectR x M ⋙ V.tensor.obj) ≅
      (e.functor.obj ((slice S).obj x)).obj.toFunctor)) ∧
    ∀ X x, Nonempty (e.functor.obj (S.tensor.obj.obj (X,x)) ≅
      (precompose W (a.equiv.functor.obj X).unmop).obj
        (e.functor.obj ((slice S).obj x)))

/-- The E-action of (8) and its commuting right translations are
induced by postcomposition and precomposition, respectively. -/
theorem restrictionAction (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W)
    (h : ExteriorModel i V S a) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧
      ∀ Y : Q, ∃ T : U ⥤ U, T.Additive ∧ PreservesFiniteLimits T ∧
        PreservesFiniteColimits T ∧
        (∀ X : E, ∀ u : U, Nonempty (T.obj (X ⊙ₗ u) ≅ X ⊙ₗ T.obj u)) ∧
        ∀ X x, Nonempty (T.obj (S.tensor.obj.obj (X,x)) ≅ S.tensor.obj.obj (X ⊗ Y,x)) := by
  let := RestrictAction.action i W
  let := RestrictAction.linearOfTensorFunctor i W k
  let := RightExactModuleFunctor.abelian k A M W
  let := RightExactModuleFunctor.finiteAbelian k A M W
  let := d.monoidal
  let F := d.equiv.functor ⋙ dualTensorFunctor k i W
  let := RestrictAction.action F R
  let := DualModel.mixed i d ex ew
  obtain ⟨e,lin,sl,pure⟩ := h
  let := LinearAction.along E e
  let := LinearAction.linearAlong E e k
  let ev := LinearAction.alongIso E e
  refine ⟨inferInstance,inferInstance,⟨e,sl,fun X x => ⟨ev X _⟩⟩,?_⟩
  intro Y
  let P := precompose W (a.equiv.functor.obj Y).unmop
  obtain ⟨_,_⟩ := precompose_exact W (a.equiv.functor.obj Y).unmop ex ex
  let T := e.functor ⋙ P ⋙ e.inverse
  let : T.Additive := Functor.additive_of_preserves_binary_products _
  let t (u : U) : e.functor.obj (T.obj u) ≅ P.obj (e.functor.obj u) := e.counitIso.app _
  refine ⟨T,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · intro X u
    let assoc : P.obj (X ⊙ₗ e.functor.obj u) ≅ X ⊙ₗ P.obj (e.functor.obj u) :=
      ObjectProperty.isoMk _ (ModuleFunctor.compAssoc (a.equiv.functor.obj Y).unmop.obj
        (e.functor.obj u).obj (F.obj X).unmop.obj).symm
    exact ⟨e.functor.preimageIso (t _ ≪≫ P.mapIso (ev X u) ≪≫ assoc ≪≫
      (actionLeft R X).mapIso (t u).symm ≪≫ (ev X _).symm)⟩
  · intro X x
    let := a.monoidal
    let H := e.functor.obj ((slice S).obj x)
    let assoc : P.obj ((precompose W (a.equiv.functor.obj X).unmop).obj H) ≅
        (precompose W (a.equiv.functor.obj X ⊗ a.equiv.functor.obj Y).unmop).obj H :=
      ObjectProperty.isoMk _ (ModuleFunctor.compAssoc (a.equiv.functor.obj Y).unmop.obj
        (a.equiv.functor.obj X).unmop.obj H.obj).symm
    let μ := (unmopFunctor _).mapIso (Functor.Monoidal.μIso a.equiv.functor X Y)
    exact ⟨e.functor.preimageIso (t _ ≪≫ P.mapIso (pure X x).some ≪≫ assoc ≪≫
      (postcompose M H).mapIso μ ≪≫ (pure (X ⊗ Y) x).some.symm)⟩

variable [IsAlgClosed k] [FiniteAbelianCategory k L] {C N D : Type*}
    [Category.{v} C] [Category.{v} N] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

/-- Theorem 4.1 with the dual action constructed from the exterior
equivalence. The remaining data on the dual arrow are its comparison
with evaluation and the linear structure of the unit slice. -/
theorem dual_action [i.Full] (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (tc : TransitiveAction C L)
    (m : ∃ x : M, ¬ IsZero x) (l : ∃ x : L, ¬ IsZero x)
    (c : DualModel k C L D) (change : BaseChange B T V)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (ext : ExteriorModel i V S a) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧
      ∀ (j : D ⥤ E) [j.Additive] [j.Monoidal] [IsTensorFunctor k j],
        EmbeddingModel j S c.equiv →
        (letI := RestrictAction.action j U; (slice S).LeftLinear D) →
        Extends j S ∧ j.Full ∧ IsExact j S := by
  obtain ⟨act,lin,res,tr⟩ := restrictionAction i d V S a (ModuleWeight.exact k ta)
    (ModuleWeight.exact k (change.transitive h.1 ta tc)) ext
  refine ⟨act,lin,res,?_⟩
  intro j _ _ _ emb sl
  have e' : Extends j S := ⟨fun X x => ⟨lineator j S sl X x⟩,tr⟩
  have r := dual_exact h e ta tc m l a d c change ev emb res e' sl
  exact ⟨e',r.1,r.2.2.2⟩

end CatLib.RelativeSequence
