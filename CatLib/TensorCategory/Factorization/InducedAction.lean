/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:26:23 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.InducedDual
public import CatLib.TensorCategory.RelativeSequence.DualTransport
public import CatLib.TensorCategory.RelativeSequence.SliceExactness
public import CatLib.CategoryTheory.Abelian.DeligneTransport

/-! # The quotient and translations of the induced action -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open RelativeSequence RightModules tensorByBimodule
attribute [local instance] Bimodule.linearModuleCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A C : Type*} {B : Type (u+1)} {Q D E L : Type*}
    [Category.{u} A] [Category.{u} C] [Category.{u} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    [Category.{u} Q] [Category.{u} D] [Category.{u} E] [Category.{u} L]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (i : A ⥤ B) [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Monoidal] [j.Additive] [IsTensorFunctor k j] (R : Mon C)
    (q : DualModel k A A Q)

/-- The regular dual acts by right translations in reverse order. -/
def reverseUnit : 𝟙_ B ≅ i.obj (q.base.functor.obj (𝟙_ Q)) := by
  let := q.monoidal
  let H := ModuleFunctor.regularDualEquivalence k A
  let : H.functor.Monoidal := inferInstanceAs (ModuleFunctor.regularDualEquivalence k A).functor.Monoidal
  let : H.inverse.Monoidal := H.inverseMonoidal
  exact Functor.Monoidal.εIso i ≪≫ i.mapIso ((unmopFunctor A).mapIso
    (Functor.Monoidal.εIso (q.equiv.functor ⋙ H.inverse)))

def reverseTensor (X Y : Q) :
    i.obj (q.base.functor.obj Y) ⊗ i.obj (q.base.functor.obj X) ≅
      i.obj (q.base.functor.obj (X ⊗ Y)) := by
  let := q.monoidal
  let H := ModuleFunctor.regularDualEquivalence k A
  let : H.functor.Monoidal := inferInstanceAs (ModuleFunctor.regularDualEquivalence k A).functor.Monoidal
  let : H.inverse.Monoidal := H.inverseMonoidal
  exact Functor.Monoidal.μIso i _ _ ≪≫ i.mapIso ((unmopFunctor A).mapIso
    (Functor.Monoidal.μIso (q.equiv.functor ⋙ H.inverse) X Y))

variable [IsAlgClosed k] [i.Full] [j.Full] (h : Exact (k := k) i j)
    (F : ModuleEquivalence C L (RightModules R.X))
    (d : DualModel k C L D)
    (b : DualModel k B (RightModules (j.mapMon.obj R).X) E)

set_option quotPrecheck false
local notation "W" => RightModules (j.mapMon.obj R).X
local notation "RM" => RightModules R.X
local notation "J" => laxImage j R

/-- Replace the first factor by the regular dual and the second module
by its original presentation. -/
def Exact.inducedProduct (h : Exact (k := k) i j) :
    DeligneTensorProduct.{u,u+1} k Q L (W) := by
  let := q.base_linear
  let : F.toFunctor.asEquivalence.functor.Linear k := ModuleFunctor.linearOfAction k F.toModuleFunctor
  exact (h.moduleProduct i j R).ofEquivalences q.base F.toFunctor.asEquivalence

include h in
def inducedSlice :
    slice (h.inducedProduct i j R q F) ≅ F.toFunctor ⋙ (J) := by
  let U := F.toFunctor ⋙ (J)
  let e := reverseUnit i q
  have w : slice (h.inducedProduct i j R q F) = U ⋙ actionLeft (W) (i.obj (q.base.functor.obj (𝟙_ Q))) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro X Y f
    change i.map (q.base.functor.map (𝟙 (𝟙_ Q))) ⊵ₗ U.obj X ≫
      i.obj (q.base.functor.obj (𝟙_ Q)) ⊴ₗ U.map f = 𝟙 _ ≫ _ ≫ 𝟙 _
    simp
  rw [w]
  exact Functor.isoWhiskerLeft U ((curriedAction B (W)).mapIso e.symm ≪≫ actionUnitNatIso B (W))


local notation "U" => h.inducedProduct i j R q F

omit [FiniteAbelianCategory k L] in
include h d b in
/-- The embedding, after changing the presentation, acts as the original
dual on the unit slice. -/
theorem slice_embedding (tc : TransitiveAction C L) (tb : TransitiveAction B (W))
    (nz : ∃ m : L, ¬ IsZero m) :
    letI := d.evalAction
    letI := b.evalAction
    ∃ (t : D ⥤ E) (_ : t.Monoidal) (_ : t.Additive) (_ : IsTensorFunctor k t) (_ : t.Full),
      ∀ X, Nonempty (slice (U) ⋙ actionLeft (W) (t.obj X) ≅ actionLeft L X ⋙ slice (U)) := by
  let := d.evalAction
  let := b.evalAction
  obtain ⟨m,hm⟩ := nz
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k R.X
  let := Bimodule.linearModuleCategory k R
  let := (d.move F).evalAction
  have n : ¬ IsZero (F.toFunctor.obj m) := fun z =>
    hm ((F.toFunctor.asEquivalence.inverse.map_isZero z).of_iso
      (F.toFunctor.asEquivalence.unitIso.app m))
  obtain ⟨t,mon,add,tens,ff,u⟩ := induced_embedding j R (d.move F) b
    (DualModel.move_transitive F tc) tb ⟨_,n⟩
  let e := inducedSlice i j R q h F
  refine ⟨t,mon,add,tens,ff,fun X => ⟨?_⟩⟩
  exact Functor.isoWhiskerRight e (actionLeft (W) (t.obj X)) ≪≫
    Functor.isoWhiskerLeft F.toFunctor (u X).some ≪≫
    Functor.isoWhiskerRight (d.moveIso F X) (J) ≪≫
    Functor.isoWhiskerLeft (actionLeft L X) e.symm

omit [FiniteAbelianCategory k L] in
include h d b in
/-- The regular dual acts by sending the first factor through the original
tensor embedding. This commutes with all B-module endofunctors. -/
theorem induced_extends (t : D ⥤ E)
    (r : letI := d.evalAction
         letI := b.evalAction
         ∀ X, Nonempty (slice (U) ⋙ actionLeft (W) (t.obj X) ≅ actionLeft L X ⋙ slice (U))) :
    letI := d.evalAction
    letI := b.evalAction
    Extends t (U) := by
  let := d.evalAction
  let := b.evalAction
  refine ⟨fun X m => ⟨(r X).some.app m⟩,?_⟩
  intro Y
  let Z := i.obj (q.base.functor.obj Y)
  let := (actionLeft_exact (M := W) Z).1
  let := (actionLeft_exact (M := W) Z).2
  refine ⟨actionLeft (W) Z,Functor.additive_of_preserves_binary_products _,inferInstance,
    inferInstance,fun X n => ⟨Functor.LeftLinear.μₗIso
      (b.equiv.functor.obj X).unmop.obj.toFunctor Z n⟩,?_⟩
  intro X m
  exact ⟨(αₗ Z (i.obj (q.base.functor.obj X)) ((J).obj (F.toFunctor.obj m))).symm ≪≫
    (actionRight B ((J).obj (F.toFunctor.obj m))).mapIso (reverseTensor i q X Y)⟩


include h in
theorem Exact.dimension_product :
    globalFPDim k B = globalFPDim k A * globalFPDim k C := by
  let := RingCategory.simpleUnit (C := A) k
  exact (h.extends_action.dimension (regular_transitive k) (regular_transitive k)
    ⟨𝟙_ A,Simple.not_isZero _⟩).2.mp h.regular_exact.2

include h d b in
/-- The induced extension is normal and its kernel is the entire dual of
the second factor. The equality of dimensions comes from the original
regular extension. -/
theorem induced_exact (tc : TransitiveAction C L) (tb : TransitiveAction B (W))
    (nz : ∃ m : L, ¬ IsZero m) :
    letI := d.evalAction
    letI := b.evalAction
    letI := RightModules.finiteAbelian_of_preservesFiniteColimits k (j.mapMon.obj R).X
    letI := d.evalLinear (ModuleWeight.exact k tc)
    letI := b.evalLinear (ModuleWeight.exact k tb)
    ∃ (t : D ⥤ E) (_ : t.Monoidal) (_ : t.Additive) (_ : IsTensorFunctor k t) (_ : t.Full),
      Extends t (U) ∧ IsExact t (U) := by
  let := d.evalAction
  let := b.evalAction
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (j.mapMon.obj R).X
  let := d.evalLinear (ModuleWeight.exact k tc)
  let := b.evalLinear (ModuleWeight.exact k tb)
  obtain ⟨t,mon,add,tens,ff,r⟩ := slice_embedding i j R q h F d b tc tb nz
  have e := induced_extends i j R q h F d b t r
  have td := d.evalTransitive tc
  have te := b.evalTransitive tb
  refine ⟨t,mon,add,tens,ff,e,surjective_of_slice t (U) r td te nz,
    (e.dimension td te nz).2.mpr ?_⟩
  let := RingCategory.simpleUnit (C := A) k
  have qa := q.dimension (regular_transitive k) ⟨𝟙_ A,Simple.not_isZero _⟩
  have nw : ∃ n : W, ¬ IsZero n := by
    obtain ⟨x,hx⟩ := nz
    exact ⟨_,slice_nonzero (T := U) hx⟩
  rw [qa,d.dimension tc nz,b.dimension tb nw,mul_comm,h.dimension_product]

end CatLib.FiniteFactorization
