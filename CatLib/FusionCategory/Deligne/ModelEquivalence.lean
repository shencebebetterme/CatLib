/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:05:35 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneTransport
public import CatLib.FusionCategory.Deligne.BraidedLift
public import CatLib.FusionCategory.Deligne.TensorExtension
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Equivalences of Deligne products

Transport the target exterior functor along the two linear equivalences.
The comparison of the abelian universal properties is then a tensor
equivalence, braided whenever the two input equivalences are braided.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
universe u

/-- Braiding preservation for a componentwise functor. -/
@[instance_reducible] def prodBraided {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory A] [BraidedCategory B]
    [BraidedCategory C] [BraidedCategory D] (F : A ⥤ C) (G : B ⥤ D)
    [F.Braided] [G.Braided] : (F.prod G).Braided where
  braided X Y := by
    apply Prod.ext
    · exact Functor.LaxBraided.braided (F := F) X.1 Y.1
    · exact Functor.LaxBraided.braided (F := G) X.2 Y.2

variable {k : Type u} [Field k] [IsAlgClosed k] {A B C D : Type (u+1)}
  [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
  [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]

/-- Replacing both factors by tensor-equivalent models preserves the product. -/
theorem tensorCongr (h : TensorCategory.IsTensorEquivalent k A C)
    (g : TensorCategory.IsTensorEquivalent k B D) :
    TensorCategory.IsTensorEquivalent k (FusionProduct k A B) (FusionProduct k C D) := by
  obtain ⟨e,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff k A C).mp h
  obtain ⟨f,n,b,r⟩ := (TensorCategory.isTensorEquivalent_iff k B D).mp g
  let P := ofFusion k A B
  let Q := (ofFusion k C D).ofEquivalences e f
  let : ((ofFusion k C D).ofEquivalences e f).tensor.obj.Monoidal :=
    inferInstanceAs (e.functor.prod f.functor ⋙ (ofFusion k C D).tensor.obj).Monoidal
  exact (TensorCategory.isTensorEquivalent_iff k _ _).mpr
    ⟨P.comparison Q, monoidalLift Q.tensor,
      rightExactFunctor_le_additiveFunctor _ _ _ (P.lift Q.tensor).property.1,
      (P.lift Q.tensor).property.2⟩

variable [BraidedCategory A] [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]

/-- The lifted equivalence acts on pure pairs by the two input equivalences. -/
theorem braidedCongr_exterior (e : A ≌ C) (f : B ≌ D)
    [e.functor.Braided] [e.functor.Additive] [e.functor.Linear k]
    [f.functor.Braided] [f.functor.Additive] [f.functor.Linear k] :
    ∃ E : LinearBraidedEquivalence k (FusionProduct k A B) (FusionProduct k C D),
      Nonempty ((ofFusion k A B).tensor.obj ⋙ E.equiv.functor ≅
        e.functor.prod f.functor ⋙ (ofFusion k C D).tensor.obj) := by
  let P := ofFusion k A B
  let Q := (ofFusion k C D).ofEquivalences e f
  let := prodBraided e.functor f.functor
  let : ((ofFusion k C D).ofEquivalences e f).tensor.obj.Braided :=
    inferInstanceAs (e.functor.prod f.functor ⋙ (ofFusion k C D).tensor.obj).Braided
  exact ⟨{ equiv := P.comparison Q
           braided := braidedLift Q.tensor
           additive := rightExactFunctor_le_additiveFunctor _ _ _ (P.lift Q.tensor).property.1
           linear := (P.lift Q.tensor).property.2 }, ⟨P.comparisonTensorIso Q⟩⟩

/-- Replacing both factors by braided-equivalent models preserves the braided product. -/
theorem braidedCongr (h : TensorCategory.IsBraidedEquivalent k A C)
    (g : TensorCategory.IsBraidedEquivalent k B D) :
    TensorCategory.IsBraidedEquivalent k (FusionProduct k A B) (FusionProduct k C D) := by
  obtain ⟨e,m,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff k A C).mp h
  obtain ⟨f,n,b,r⟩ := (TensorCategory.isBraidedEquivalent_iff k B D).mp g
  obtain ⟨E,_⟩ := braidedCongr_exterior (k := k) e f
  exact (TensorCategory.isBraidedEquivalent_iff_nonempty k _ _).mpr ⟨E⟩

end CatLib.DeligneTensorProduct
