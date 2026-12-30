/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:36:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeSemisimple
public import CatLib.CategoryTheory.Semisimple.DominantConstituents
public import CatLib.TensorCategory.Center.RelativeAdjunction
public import CatLib.FusionCategory.Center.CentralEnd

/-!
# Induction from a finite tensor subcategory in arbitrary semisimple rank

The relative end is a direct sum over simples of the test category. Its
unit summand gives dominance, and its adjunction bounds the number of
simple objects lying over any fixed finite set of simple constituents.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace IsTensorSubcategory
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] {P : ObjectProperty C} [P.IsMonoidal] (h : IsTensorSubcategory P)
    (ss : ∀ X : C, IsFiniteSemisimple X) (k : Type*) [Field k] [IsAlgClosed k] [Linear k C]
    [IsTensorCategory k C] (fin : Set.Finite {i : SimpleClass C | P i.rep})

local notation "R" => RelativeCenter P.ι
local notation "N" => P.FullSubcategory
local notation "U" => RelativeCenter.forget P.ι

include h ss k fin in
/-- Induction needs finitely many test simples, but no bound on the ambient rank. -/
theorem relativeCenter_induction : IsDominant (U) ∧
    ∃ I : C ⥤ R, Nonempty ((U) ⊣ I) ∧
      ∀ (V : C) (S : Set (SimpleClass C)),
        (∀ T : N, simpleSupport S ((T.obj ⊗ V) ⊗ (T.objᘁ : C))) →
          simpleSupport S (I.obj V).1 := by
  let := h.rigidCategory
  let := h.abelian
  let := h.fusionOfFiniteSupport ss k fin
  let := SimpleClass.fintype k N
  let W (V : C) (i : SimpleClass N) := (i.rep.obj ⊗ V) ⊗ (i.rep.objᘁ : C)
  let E (V : C) := ⨁ W V
  let e (V A : C) : (A ⟶ E V) ≃ (P.ι ⋙ tensorLeft A ⟶ P.ι ⋙ tensorRight V) :=
    (homBiproductLinearEquiv k A (W V)).toEquiv.trans
      ((Equiv.piCongrRight (fun i : SimpleClass N =>
        (tensorRightHomEquiv A i.rep.obj (i.rep.objᘁ : C) (i.rep.obj ⊗ V)).symm)).trans
      (natTransSimpleEquiv k (P.ι ⋙ tensorLeft A) (P.ι ⋙ tensorRight V)).symm)
  have app (V A : C) (f : A ⟶ E V) (i : SimpleClass N) :
      (e V A f).app i.rep =
        (tensorRightHomEquiv A i.rep.obj (i.rep.objᘁ : C) (i.rep.obj ⊗ V)).symm
          (f ≫ biproduct.π (W V) i) :=
    congrFun ((natTransSimpleEquiv k (P.ι ⋙ tensorLeft A)
      (P.ι ⋙ tensorRight V)).apply_symm_apply _) i
  let p (V : C) : RelativeEnd.Presentation P V := {
    obj := E V
    ev := e V _ (𝟙 _)
    bij A := by
      have eq : (fun f : A ⟶ E V => (RelativeEnd.left P).map f ≫ e V _ (𝟙 _)) =
          (fun f : A ⟶ E V => e V A f) := by
        funext f
        apply (natTransSimpleEquiv k (P.ι ⋙ tensorLeft A) (P.ι ⋙ tensorRight V)).injective
        funext i
        change f ▷ i.rep.obj ≫ (e V _ (𝟙 _)).app i.rep = (e V A f).app i.rep
        rw [app, app, Category.id_comp, tensorRightHomEquiv_symm_naturality]
      rw [eq]
      exact (e V A).bijective }
  let d := fun T : N => (h.dual T.property).1
  refine ⟨?_, _, ⟨(RelativeEnd.adjunction d p).2⟩, ?_⟩
  case refine_2 =>
    intro V S ht i
    rintro ⟨f,hf⟩
    change i.rep ⟶ E V at f
    by_contra ne
    apply hf
    apply biproduct.hom_ext
    intro j
    rw [zero_comp]
    exact not_ne_iff.mp fun nz => ne (ht j.rep i ⟨_,nz⟩)
  intro V
  let i := fusionUnitClass (C := N) k
  let j : i.rep.obj ≅ 𝟙_ C := P.ι.mapIso (fusionUnitClassRepIso k)
  let l : (i.rep.objᘁ : C) ≅ 𝟙_ C := (dualIso j).symm
  let a : W V i ≅ V := tensorIso (whiskerRightIso j V) l ≪≫ (ρ_ _ ) ≪≫ (λ_ V)
  exact ⟨RelativeEnd.inductionObj (p V) d, W V i, biproduct.ι (W V) i, a.hom,
    inferInstance, inferInstance⟩

omit [RigidCategory C] in
/-- Each simple relative central object embeds into the induction of
one of its carrier constituents. -/
theorem relativeCenter_occurs {I : C ⥤ R} (a : (U) ⊣ I) (j : SimpleClass R)
    (s : IsFiniteSemisimple j.rep.1) : ∃ i : SimpleClass C, (∃ p : i.rep ⟶ j.rep.1, p ≠ 0) ∧
      ∃ g : j.rep ⟶ I.obj i.rep, g ≠ 0 := by
  have nz : 𝟙 j.rep.1 ≠ 0 := fun hz => id_nonzero j.rep
    ((U).map_injective (by rw [(U).map_id,(U).map_zero]; exact hz))
  obtain ⟨i,⟨f,hf⟩,hi⟩ := s.exists_simple_source (𝟭 C) nz
  let g := (a.homEquiv j.rep i.rep) f
  have hg : g ≠ 0 := by
    intro hz
    have e := (a.homEquiv j.rep i.rep).symm_apply_apply f
    change (U).map g ≫ a.counit.app i.rep = f at e
    exact hf (by simpa only [hz, Functor.map_zero, zero_comp] using e.symm)
  exact ⟨i,hi,g,hg⟩

include h ss k fin in
/-- Above a finite set of carrier labels there are only finitely many
simple relative central objects, even without a dimension condition. -/
theorem relativeCenter_finite_over {T : Set (SimpleClass C)} (ht : T.Finite) :
    Set.Finite {i : SimpleClass R | simpleSupport T i.rep.1} := by
  obtain ⟨_,I,⟨a⟩,_⟩ := h.relativeCenter_induction ss k fin
  let series (i : SimpleClass C) :=
    (LocallyFinite.finite_length (k := k) (I.obj i.rep)).some
  refine (ht.biUnion (fun i _ => (series i).factors.toFinset.finite_toSet)).subset ?_
  intro j hj
  obtain ⟨i,hi,g,hg⟩ := relativeCenter_occurs a j (ss _)
  refine Set.mem_biUnion (hj i hi) ?_
  simpa using simple_mem_factors_of_map (series i) g hg

end IsTensorSubcategory
end CatLib
