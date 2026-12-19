/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:29:49 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.FromFactorization
public import CatLib.FusionCategory.Deligne.FromTranslations
public import CatLib.FusionCategory.Deligne.FactorExtension

/-! # The exact sequence attached to an exact fusion factorization -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses.ExactFactorization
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
open RelativeSequence
attribute [local instance] inclusion fusionCategory
set_option backward.isDefEq.respectTransparency false
universe m
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [CategoryTheory.Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}
    {L : Type m} [CategoryTheory.Category.{u} L] [Abelian L] [Linear k L]
    [FiniteAbelianCategory k L] [MonoidalLeftAction T.Category L] [LinearModuleCategory T.Category L k]

/-- Gelaki 4.1(ii). From the factorization and any nonzero exact
indecomposable module over T, construct the relative exact sequence
with kernel the dual of T and quotient the regular dual of S. -/
theorem exists_dual_sequence (h : S.ExactFactorization T)
    (ex : IsExactModuleAction T.Category L) (ind : IsIndecomposableModuleCategory k T.Category L)
    (nz : ∃ x : L, ¬ IsZero x) :
    ∃ (W : Type (u+1)) (_ : CategoryTheory.Category.{u} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction C W) (_ : LinearModuleCategory C W k)
      (V : DeligneTensorProduct.{u,u+1} k S.Category L W)
      (Q : Type (u+1)) (_ : CategoryTheory.Category.{u} Q) (_ : FusionCategory k Q)
      (D : Type (max (u+1) m)) (_ : CategoryTheory.Category.{u} D) (_ : FusionCategory k D)
      (E : Type (u+1)) (_ : CategoryTheory.Category.{u} E) (_ : FusionCategory k E)
      (q : DualModel k S.Category S.Category Q) (d : DualModel k T.Category L D) (b : DualModel k C W E)
      (U : DeligneTensorProduct.{u,u+1} k Q L W)
      (t : D ⥤ E) (_ : t.Monoidal) (_ : t.Additive) (_ : IsTensorFunctor k t) (_ : t.Full),
      letI := d.evalAction
      letI := b.evalAction
      ∃ (_ : LinearModuleCategory D L k) (_ : LinearModuleCategory E W k),
        TransitiveAction C W ∧ TransitiveAction D L ∧ TransitiveAction E W ∧
        (∀ X x, Nonempty (U.tensor.obj.obj (X,x) ≅ V.tensor.obj.obj (q.base.functor.obj X,x))) ∧
        (∀ (X : S.Category) x, Nonempty (X.obj ⊙ₗ (slice V).obj x ≅ V.tensor.obj.obj (X,x))) ∧
        (∀ (Y : T.Category) x, Nonempty (Y.obj ⊙ₗ (slice V).obj x ≅ (slice V).obj (Y ⊙ₗ x))) ∧
        Extends t U ∧ IsExact t U ∧ ExteriorRight.FunctorPresentation U b t := by
  have e : FiniteFactorization.Exact (k := k) S.property.ι T.property.ι :=
    FiniteFactorization.exact_of_product h.product.swap (fun _ _ => ⟨Iso.refl _⟩)
  obtain ⟨W,_,_,_,_,_,_,V,Q,_,_,D,_,_,E,_,_,q,d,b,U,t,mon,add,tens,ff,
    ld,le,tb,td,te,p,r,s,ext,seq,fp⟩ := e.exists_dual_sequence ex ind nz
  let := q.fusion (ModuleWeight.exact k (regular_transitive k))
  let := b.fusion (ModuleWeight.exact k tb)
  let := d.fusion ex
  let := FusionCategory.ofExisting k Q
  let := FusionCategory.ofExisting k E
  let := FusionCategory.ofExisting k D
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,
    Q,inferInstance,inferInstance,D,inferInstance,inferInstance,E,inferInstance,inferInstance,
    q,d,b,U,t,mon,add,tens,ff,ld,le,tb,td,te,p,r,s,ext,seq,fp⟩

/-- Gelaki 4.1(ii). From the factorization and any nonzero exact
indecomposable module over T, construct the relative exact sequence
with kernel the dual of T and quotient the regular dual of S. -/
theorem exists_dual_extension (h : S.ExactFactorization T)
    (ex : IsExactModuleAction T.Category L) (ind : IsIndecomposableModuleCategory k T.Category L)
    (nz : ∃ x : L, ¬ IsZero x) :
    ∃ (W : Type (u+1)) (_ : CategoryTheory.Category.{u} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction C W) (_ : LinearModuleCategory C W k)
      (V : DeligneTensorProduct.{u,u+1} k S.Category L W)
      (Q : Type (u+1)) (_ : CategoryTheory.Category.{u} Q) (_ : FusionCategory k Q)
      (D : Type (max (u+1) m)) (_ : CategoryTheory.Category.{u} D) (_ : FusionCategory k D)
      (E : Type (u+1)) (_ : CategoryTheory.Category.{u} E) (_ : FusionCategory k E)
      (q : DualModel k S.Category S.Category Q) (d : DualModel k T.Category L D) (b : DualModel k C W E)
      (U : DeligneTensorProduct.{u,u+1} k Q L W)
      (t : D ⥤ E) (_ : t.Monoidal) (_ : t.Additive) (_ : IsTensorFunctor k t) (_ : t.Full),
      letI := d.evalAction
      letI := b.evalAction
      ∃ (_ : LinearModuleCategory D L k) (_ : LinearModuleCategory E W k),
        TransitiveAction C W ∧ TransitiveAction D L ∧ TransitiveAction E W ∧
        (∀ X x, Nonempty (U.tensor.obj.obj (X,x) ≅ V.tensor.obj.obj (q.base.functor.obj X,x))) ∧
        (∀ (X : S.Category) x, Nonempty (X.obj ⊙ₗ (slice V).obj x ≅ V.tensor.obj.obj (X,x))) ∧
        (∀ (Y : T.Category) x, Nonempty (Y.obj ⊙ₗ (slice V).obj x ≅ (slice V).obj (Y ⊙ₗ x))) ∧
        Extends t U ∧ IsExact t U := by
  obtain ⟨W,_,_,_,_,_,_,V,Q,_,_,D,_,_,E,_,_,q,d,b,U,t,mon,add,tens,ff,
    ld,le,tb,td,te,p,r,s,ext,seq,_⟩ := h.exists_dual_sequence ex ind nz
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,
    Q,inferInstance,inferInstance,D,inferInstance,inferInstance,E,inferInstance,inferInstance,
    q,d,b,U,t,mon,add,tens,ff,ld,le,tb,td,te,p,r,s,ext,seq⟩

end CatLib.ClosedSimpleClasses.ExactFactorization
