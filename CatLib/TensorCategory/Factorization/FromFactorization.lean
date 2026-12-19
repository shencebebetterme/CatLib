/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:29:00 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.RegularQuotient

/-! # The exact sequence attached to a finite exact factorization -/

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
universe a c m
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type a} {C : Type c}
    {B : Type (u+1)} {L : Type m}
    [Category.{u} A] [Category.{u} C] [Category.{u} B] [Category.{u} L]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Monoidal] [j.Additive] [IsTensorFunctor k j] [j.Full]

/-- Basak–Gelaki 5.1(2). An arbitrary nonzero exact indecomposable module
over the second factor yields a relative exact sequence of tensor duals.
The two products display the induced module and the quotient action. -/
theorem Exact.exists_dual_sequence (h : Exact (k := k) i j)
    (ex : IsExactModuleAction C L) (ind : IsIndecomposableModuleCategory k C L)
    (nz : ∃ x : L, ¬ IsZero x) :
    ∃ (W : Type (u+1)) (_ : Category.{u} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction B W) (_ : LinearModuleCategory B W k)
      (V : DeligneTensorProduct.{u,u+1} k A L W)
      (Q : Type (max a u)) (_ : Category.{u} Q) (_ : FiniteTensorCategory k Q)
      (D : Type (max c m u)) (_ : Category.{u} D) (_ : FiniteTensorCategory k D)
      (E : Type (u+1)) (_ : Category.{u} E) (_ : FiniteTensorCategory k E)
      (q : DualModel k A A Q) (d : DualModel k C L D) (b : DualModel k B W E)
      (U : DeligneTensorProduct.{u,u+1} k Q L W)
      (t : D ⥤ E) (_ : t.Monoidal) (_ : t.Additive) (_ : IsTensorFunctor k t) (_ : t.Full),
      letI := d.evalAction
      letI := b.evalAction
      ∃ (_ : LinearModuleCategory D L k) (_ : LinearModuleCategory E W k),
        TransitiveAction B W ∧ TransitiveAction D L ∧ TransitiveAction E W ∧
        (∀ X x, Nonempty (U.tensor.obj.obj (X,x) ≅ V.tensor.obj.obj (q.base.functor.obj X,x))) ∧
        (∀ X x, Nonempty (i.obj X ⊙ₗ (slice V).obj x ≅ V.tensor.obj.obj (X,x))) ∧
        (∀ Y x, Nonempty (j.obj Y ⊙ₗ (slice V).obj x ≅ (slice V).obj (Y ⊙ₗ x))) ∧
        Extends t U ∧ IsExact t U ∧ ExteriorRight.FunctorPresentation U b t := by
  have tc := ind.transitive k ex
  obtain ⟨R,⟨F⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := C) (M := L) k
  let W := RightModules (j.mapMon.obj R).X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (j.mapMon.obj R).X
  let := Bimodule.linearModuleCategory k (j.mapMon.obj R)
  let := Bimodule.linearModuleCategory k R
  have tb := h.module_transitive R (DualModel.move_transitive F tc)
  let : F.toFunctor.asEquivalence.functor.Linear k := ModuleFunctor.linearOfAction k F.toModuleFunctor
  let : (CategoryTheory.Equivalence.refl : A ≌ A).functor.Linear k :=
    (inferInstance : (𝟭 A).Linear k)
  let V := (h.moduleProduct i j R).ofEquivalences (CategoryTheory.Equivalence.refl : A ≌ A)
    F.toFunctor.asEquivalence
  have nw : ∃ x : W, ¬ IsZero x := by
    obtain ⟨x,hx⟩ := nz
    exact ⟨_,slice_nonzero (T := V) hx⟩
  have ta := regular_transitive (D := A) k
  let := RingCategory.simpleUnit (C := A) k
  obtain ⟨Q,_,_,q,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k ta) (ta.indecomposable k) ⟨𝟙_ A,Simple.not_isZero _⟩
  obtain ⟨D,_,_,d,_⟩ := DualModel.exists_evaluation ex ind nz
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tb) (tb.indecomposable k) nw
  let := d.evalAction
  let := b.evalAction
  let := d.evalLinear ex
  let := b.evalLinear (ModuleWeight.exact k tb)
  obtain ⟨t,mon,add,tens,ff,res,seq⟩ := induced_exact i j R q h F d b tc tb nz
  have fp := ExteriorRight.presentation _ _ _ (regularPair i j R q h F) b t
    (b.evalLinear (ModuleWeight.exact k tb)) (d.evalTransitive tc) res seq
  let J := F.toFunctor ⋙ laxImage j R
  let e (x : L) : (slice V).obj x ≅ J.obj x :=
    (actionRight B (J.obj x)).mapIso (Functor.Monoidal.εIso i).symm ≪≫ λₗ[B] _
  refine ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,
    Q,inferInstance,inferInstance,D,inferInstance,inferInstance,E,inferInstance,inferInstance,
    q,d,b,h.inducedProduct i j R q F,t,mon,add,tens,ff,inferInstance,inferInstance,tb,
    d.evalTransitive tc,b.evalTransitive tb,fun X x => ⟨Iso.refl _⟩,
    fun X x => ⟨(actionLeft W (i.obj X)).mapIso (e x)⟩,?_,res,seq,fp⟩
  intro Y x
  exact ⟨(actionLeft W (j.obj Y)).mapIso (e x) ≪≫ imageAction j R Y (F.toFunctor.obj x) ≪≫
    (laxImage j R).mapIso (Functor.LeftLinear.μₗIso F.toFunctor Y x) ≪≫ (e _).symm⟩

/-- Basak–Gelaki 5.1(2). An arbitrary nonzero exact indecomposable module
over the second factor yields a relative exact sequence of tensor duals.
The two products display the induced module and the quotient action. -/
theorem Exact.exists_dual_extension (h : Exact (k := k) i j)
    (ex : IsExactModuleAction C L) (ind : IsIndecomposableModuleCategory k C L)
    (nz : ∃ x : L, ¬ IsZero x) :
    ∃ (W : Type (u+1)) (_ : Category.{u} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction B W) (_ : LinearModuleCategory B W k)
      (V : DeligneTensorProduct.{u,u+1} k A L W)
      (Q : Type (max a u)) (_ : Category.{u} Q) (_ : FiniteTensorCategory k Q)
      (D : Type (max c m u)) (_ : Category.{u} D) (_ : FiniteTensorCategory k D)
      (E : Type (u+1)) (_ : Category.{u} E) (_ : FiniteTensorCategory k E)
      (q : DualModel k A A Q) (d : DualModel k C L D) (b : DualModel k B W E)
      (U : DeligneTensorProduct.{u,u+1} k Q L W)
      (t : D ⥤ E) (_ : t.Monoidal) (_ : t.Additive) (_ : IsTensorFunctor k t) (_ : t.Full),
      letI := d.evalAction
      letI := b.evalAction
      ∃ (_ : LinearModuleCategory D L k) (_ : LinearModuleCategory E W k),
        TransitiveAction B W ∧ TransitiveAction D L ∧ TransitiveAction E W ∧
        (∀ X x, Nonempty (U.tensor.obj.obj (X,x) ≅ V.tensor.obj.obj (q.base.functor.obj X,x))) ∧
        (∀ X x, Nonempty (i.obj X ⊙ₗ (slice V).obj x ≅ V.tensor.obj.obj (X,x))) ∧
        (∀ Y x, Nonempty (j.obj Y ⊙ₗ (slice V).obj x ≅ (slice V).obj (Y ⊙ₗ x))) ∧
        Extends t U ∧ IsExact t U := by
  obtain ⟨W,_,_,_,_,_,_,V,Q,_,_,D,_,_,E,_,_,q,d,b,U,t,mon,add,tens,ff,
    ld,le,tb,td,te,p,r,s,ext,seq,_⟩ := h.exists_dual_sequence ex ind nz
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,
    Q,inferInstance,inferInstance,D,inferInstance,inferInstance,E,inferInstance,inferInstance,
    q,d,b,U,t,mon,add,tens,ff,ld,le,tb,td,te,p,r,s,ext,seq⟩

end CatLib.FiniteFactorization
