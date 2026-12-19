/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:12:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeSecondFull
public import CatLib.TensorCategory.RelativeSequence.GeneralBaseChange
public import CatLib.TensorCategory.RelativeSequence.DualEvaluation

/-! # Fullness of the induced embedding of dual categories -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {C M : Type*} {N : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)
variable {L W : Type (v+1)} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)

variable {B : Type*} [Category.{v} B] [FiniteTensorCategory k B]
local notation "P" => base T V
set_option quotPrecheck false
local notation "Z" => (base T V).tensor.obj.toFunctor

variable [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [FiniteAbelianCategory k L] [FiniteAbelianCategory k W]
    {D E : Type*} [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (c : DualModel k C L D)

def secondSlice (m : M) :
    letI := regularRight T
    Prod.sectR ((slice T).obj m) L ⋙ (Z) ≅ Prod.sectL L m ⋙ V.tensor.obj := by
  let := regularRight T
  refine NatIso.ofComponents (fun l => (unitBase T V).app (l,m)) ?_
  intro x y f
  have e := (unitBase T V).hom.naturality (f ×ₘ 𝟙 m)
  change (Z).map ((slice T).map (𝟙 m) ×ₘ f) ≫ _ = _ at e
  rw [CategoryTheory.Functor.map_id] at e
  exact e

omit [FiniteAbelianCategory k N] [FiniteAbelianCategory k L] [FiniteAbelianCategory k W] in
theorem secondSlice_ff (m : M) [Simple m] :
    letI := regularRight T
    Nonempty (Prod.sectR ((slice T).obj m) L ⋙ (Z)).FullyFaithful := by
  let := regularRight T
  let ff := exterior_embedding V m
  let := ff.full
  let := ff.faithful
  let := Functor.Full.of_iso (secondSlice T V m).symm
  let := Functor.Faithful.of_iso (secondSlice T V m).symm
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

omit [FiniteAbelianCategory k L] in
theorem second_full (m : M) [Simple m] :
    letI := rightAction T
    letI := regularRight T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    letI := (base T V).firstAction F
    letI := base_linear T V F
    TransitiveAction B N → ((P).secondLift F).Full := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  let := (base T V).firstAction F
  let := base_linear T V F
  intro t
  apply (P).secondLift_full F ((slice T).obj m) (secondSlice_ff T V m).some
  exact ModuleInternalHom.generator_of_reachable k (ModuleWeight.exact k t)
    ((t.indecomposable k).reachable k (ModuleWeight.exact k t))
    (slice_nonzero (Simple.not_isZero m))

include c in
theorem dual_embedding (tc : TransitiveAction C L)
    (m : M) [Simple m] {l : L} (hl : ¬ IsZero l) :
    letI := rightAction T
    letI := regularRight T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    letI := (base T V).firstAction F
    letI := base_linear T V F
    ∀ (b : DualModel k B W E), TransitiveAction B N → TransitiveAction B W →
    letI := c.monoidal
    letI := b.monoidal
    letI := (P).secondMonoidal F
    ∃ (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (z : j ⋙ b.equiv.functor ≅ c.equiv.functor ⋙ reversedFunctor ((P).secondLift F)),
      z.hom.IsMonoidal := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  let := (base T V).firstAction F
  let := base_linear T V F
  intro b tn tw
  let := c.monoidal
  let := b.monoidal
  let := (P).secondMonoidal F
  let : b.equiv.inverse.Monoidal := b.equiv.inverseMonoidal
  let := second_full T V m F tn
  let H := c.equiv.functor ⋙ reversedFunctor ((P).secondLift F)
  let j := H ⋙ b.equiv.inverse
  let z : j ⋙ b.equiv.functor ≅ H :=
    Functor.associator H b.equiv.inverse b.equiv.functor ≪≫
      Functor.isoWhiskerLeft H b.equiv.counitIso ≪≫ H.rightUnitor
  let r := (slice T).obj m
  let I := Prod.sectR r L ⋙ (Z)
  let ff := (secondSlice_ff T V m).some
  have h : ¬ IsZero (I.obj l) := by
    intro q
    exact hl ((IsZero.iff_id_eq_zero _).mpr (ff.map_injective (q.eq_of_src _ _)))
  let : I.Linear k := ((P).tensor.property.2 r).2
  let : PreservesFiniteColimits I := ((P).tensor.property.2 r).1
  have u : letI := c.evalAction
           letI := b.evalAction
           j ⋙ actionRight E (I.obj l) ≅ actionRight D l ⋙ I := by
    let := c.evalAction
    let := b.evalAction
    let K := unmopFunctor _ ⋙ (rightExactModuleFunctor B W W k).ι ⋙ ModuleFunctor.forget ⋙
      (CategoryTheory.evaluation W W).obj (I.obj l)
    refine Functor.isoWhiskerRight z K ≪≫ NatIso.ofComponents
      (fun X => (P).secondIso (c.equiv.functor.obj X).unmop r l) ?_
    intro X Y f
    exact (P).second_map (c.equiv.functor.map f).unmop r l
  obtain ⟨ja,jt⟩ := DualModel.tensor_of_intertwiner c b tc tw I l h j u
  let : (reversedFunctor ((P).secondLift F)).Full :=
    ⟨fun {X Y} f => by
      obtain ⟨g,e⟩ := ((P).secondLift F).map_surjective (X := X.unmop) (Y := Y.unmop) f.unmop
      exact ⟨g.mop,Quiver.Hom.unmop_inj e⟩⟩
  refine ⟨j,inferInstance,ja,jt,inferInstance,z,?_⟩
  let : b.equiv.counitIso.hom.IsMonoidal := inferInstanceAs b.equiv.counit.IsMonoidal
  exact inferInstanceAs (((Functor.associator H b.equiv.inverse b.equiv.functor).hom ≫
    Functor.whiskerLeft H b.equiv.counitIso.hom ≫ H.rightUnitor.hom).IsMonoidal)

end CatLib.RelativeSequence.ExteriorRight
