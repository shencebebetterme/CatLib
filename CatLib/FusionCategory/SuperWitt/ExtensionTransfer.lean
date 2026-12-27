/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:11:31 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.BaseChangeFunctor
public import CatLib.FusionCategory.SuperWitt.ProductExistence
public import CatLib.FusionCategory.Witt.ScalarExtension.Equivalence
public import CatLib.FusionCategory.SuperWitt.ExtensionExistence

/-!
# Minimal extensions in characteristic zero

Descend the embedding and extension of a complex realization to the
common algebraically closed field of definition, and then extend scalars
to the original field. Full faithfulness and minimality can both be
checked by dimension.

Reference: Johnson-Freyd and Reutter, *Minimal nondegenerate extensions*.
Part of quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ScalarExtension Witt.ChangeField
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts ScalarExtension.linear extended
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CharZero K] [CharZero L] {B : Type 1} [Category.{0} B] [BraidedFusionCategory K B]

omit [IsAlgClosed L] [CharZero K] [CharZero L] in
theorem ScalarExtension.embedding_descent [Algebra K L]
    {U : Type 1} [Category.{0} U] [BraidedFusionCategory K U]
    (G : ScalarExtension K L B ⥤ ScalarExtension K L U)
    [G.Additive] [G.Linear L] [G.Braided] (g : G.FullyFaithful) :
    ∃ i : LinearBraidedEmbedding K B U,
      Nonempty (ScalarExtension.of K L B ⋙ G ≅ i.F ⋙ ScalarExtension.of K L U) := by
  let : Linear.IsFiniteSemisimple K B :=
    Linear.IsFiniteSemisimple.of_finiteAbelian K B (IsMultifusionCategory.semisimple (k := K))
  obtain ⟨F,a,l,b,⟨e⟩⟩ := exists_braided_form G
  let := faithful_of_fusionTensorFunctor K F
  let : F.Full := by
    constructor
    intro U V
    let I := ScalarExtension.of K L B
    have d : Module.finrank K (U ⟶ V) = Module.finrank K (F.obj U ⟶ F.obj V) :=
      (ScalarExtension.finrank (K:=K) L U V).symm.trans
        ((LinearEquiv.ofBijective (G.mapLinearMap L)
          (g.map_bijective (I.obj U) (I.obj V))).finrank_eq.trans
        ((Linear.homCongr L (e.app U) (e.app V)).finrank_eq.trans
          (ScalarExtension.finrank (K:=K) L (F.obj U) (F.obj V))))
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := F.mapLinearMap K) d).mp F.map_injective
  exact ⟨{ F := F, ff := Functor.FullyFaithful.ofFullyFaithful F },⟨e⟩⟩

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory K C] [BraidedFusionCategory L D]

omit [CharZero K] in
/-- Transfer a nondegenerate ambient model and the embedding into it
along a common form of its subcategory. -/
theorem CommonBraidedForm.transfer_embedding (r : CommonBraidedForm K L C D)
    {Y : Witt.Model L} (j : LinearBraidedEmbedding L D Y.C) :
    ∃ X : Witt.Model K, Nonempty (LinearBraidedEmbedding K C X.C) ∧
      fusionGlobalFPDim (C := X.C) K = fusionGlobalFPDim (C := Y.C) L := by
  let := r.left.field.toAlgebra
  let := r.right.field.toAlgebra
  obtain ⟨p⟩ := r.left.realizes
  obtain ⟨q⟩ := r.right.realizes
  obtain ⟨T,⟨e⟩⟩ := exists_form (K := r.K) L Y
  let := j.ff.full
  let := j.ff.faithful
  let G := q.lift ⋙ j.F ⋙ e.symm.equiv.functor
  obtain ⟨i,_⟩ := ScalarExtension.embedding_descent (U:=T.C) G (Functor.FullyFaithful.ofFullyFaithful G)
  let t : Realizes r.K K (i.F ⋙ ScalarExtension.of r.K K T.C) :=
    { hom := fun U V => LinearEquiv.baseChange r.K K _ _
        (LinearEquiv.ofBijective (i.F.mapLinearMap r.K) (i.ff.map_bijective U V))
      map := fun _ => rfl }
  let : p.lift.IsEquivalence := {}
  let E : LinearBraidedEquivalence K (ScalarExtension r.K K r.B) C :=
    { equiv := p.lift.asEquivalence
      braided := inferInstanceAs p.lift.Braided
      additive := inferInstanceAs p.lift.Additive
      linear := inferInstanceAs (p.lift.Linear K) }
  let H := E.symm.equiv.functor ⋙ t.lift
  refine ⟨model K T,⟨{ F := H, ff := Functor.FullyFaithful.ofFullyFaithful H }⟩,?_⟩
  exact (common K T).globalFPDim.symm.trans
    ((common L T).globalFPDim.trans (fusionGlobalFPDim_equivalence L e.equiv))


namespace SuperWitt

/-- The existence of a minimal nondegenerate extension is independent of
the chosen algebraically closed ground field of characteristic zero. -/
theorem Model.exists_minimalExtension_over (X : Model K) :
    ∃ (T : Witt.Model K) (i : LinearBraidedEmbedding K X.C T.C),
      IsMinimalExtension X T i := by
  obtain ⟨D,cat,fus,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form K X.C
  obtain ⟨s⟩ := r.slight X.base
  let Y : Model ℂ := ⟨D,s⟩
  obtain ⟨U,j,_,d,_⟩ := Y.exists_minimalExtension
  obtain ⟨T,⟨i⟩,a⟩ := r.transfer_embedding (Y:=U) j
  refine ⟨T,i,(isMinimalExtension_iff i).mpr ?_⟩
  exact (congrArg (2 * ·) r.globalFPDim).trans (d.symm.trans a.symm)

theorem Model.exists_lift_over (X : Model K) :
    ∃ T : Witt.Model K, baseChange K (Witt.classOf T) = classOf X := by
  obtain ⟨T,i,m⟩ := X.exists_minimalExtension_over
  exact ⟨T,baseChange_of_minimalExtension i m⟩

/-- Superization is surjective over an arbitrary small algebraically
closed field of characteristic zero. -/
theorem baseChange_surjective_over : Function.Surjective (baseChange K) := by
  intro x
  obtain ⟨X,rfl⟩ := classOf_surjective_over x
  obtain ⟨T,h⟩ := X.exists_lift_over
  exact ⟨Witt.classOf T,h⟩

end SuperWitt
end CatLib
