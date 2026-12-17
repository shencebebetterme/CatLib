/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.RecognitionSquare
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.DiagramSymmetry
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugePresentation
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Positive

/-! # Tensor recognition of the positive Hecke category

Two marked positive realizations of the A₃ Hecke rules are equivalent
through a linear tensor equivalence taking each of the 24 simple objects
to its namesake. The construction uses the common local interchange
matrices, without assuming a universal property or a functor between
the given categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules

open CategoryTheory MonoidalCategory Actions GeneratorInterchange RankTen.Path RankTen.Path.Recognition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

universe u
variable {C D : Type u} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (H : HeckeRules C) (K : HeckeRules D)

private theorem generates_all : Generates ℂ (fun c => (H.gen c).rep) := by
  intro P h g m t i
  obtain ⟨v,rfl⟩ := H.e.surjective i
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases eq : v = 0
    · subst v
      rw [H.unit]
      exact t _ _ h (fusionUnitClassRepIso ℂ).symm
    obtain ⟨x,lt,c,_,r⟩ := Actions.predecessor v eq
    exact t _ _ (m _ _ (ih x lt) (g c)) (H.step x c v r).some

private theorem linear_equivalence :
    ∃ E : C ≌ D, E.functor.Additive ∧ E.functor.Linear ℂ ∧
      ∀ i, Nonempty (E.functor.obj (H.e i).rep ≅ (K.e i).rep) := by
  let A := SimpleClass.gradedEquivalence H.e (split_of_isAlgClosed C ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ))
  let B := SimpleClass.gradedEquivalence K.e (split_of_isAlgClosed D ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ))
  let : A.functor.Linear ℂ := inferInstanceAs ((SimpleClass.multiplicities H.e).Linear ℂ)
  let : A.functor.Additive := inferInstanceAs (SimpleClass.multiplicities (k := ℂ) H.e).Additive
  let : B.functor.Linear ℂ := inferInstanceAs ((SimpleClass.multiplicities K.e).Linear ℂ)
  let : B.functor.Additive := inferInstanceAs (SimpleClass.multiplicities (k := ℂ) K.e).Additive
  refine ⟨A.trans B.symm, inferInstanceAs (A.functor ⋙ B.inverse).Additive,
    inferInstanceAs ((A.functor ⋙ B.inverse).Linear ℂ), fun i => ?_⟩
  let f := SimpleClass.multiplicitiesRepIso H.e (split_of_isAlgClosed C ℂ) i
  let g := SimpleClass.multiplicitiesRepIso K.e (split_of_isAlgClosed D ℂ) i
  exact ⟨B.inverse.mapIso (f ≪≫ g.symm) ≪≫ (B.unitIso.app (K.e i).rep).symm⟩

/-- A matching of the local presentations determines a tensor equivalence
of the actual categories with the prescribed simple labels. -/
theorem equivalence_of_presentations
    (P : Presentation H.e H.unit) (Q : Presentation K.e K.unit) :
    ∃ E : C ≌ D, Nonempty E.functor.Monoidal ∧ E.functor.Additive ∧ E.functor.Linear ℂ ∧
      ∀ i, Nonempty (E.functor.obj (H.e i).rep ≅ (K.e i).rep) := by
  obtain ⟨E,add,lin,a⟩ := H.linear_equivalence K
  let e (i : Label) : atLabel K.e i ≅ E.functor.obj (atLabel H.e i) :=
    atIso K.e K.unit i ≪≫ (a i).some.symm ≪≫ E.functor.mapIso (atIso H.e H.unit i).symm
  let u : 𝟙_ D ≅ E.functor.obj (𝟙_ C) := e 0
  refine ⟨E,?_,add,lin,a⟩
  exact GeneratorInterchange.monoidal ℂ u _ _ H.generates_all
    (l H K P Q E.functor e) (r H K P Q E.functor e) (crosses H K P Q E.functor e)

/-- Recognition of the positive type A₃ category from its fusion rules. -/
theorem equivalence_of_positive (pu : IsPseudoUnitary C) (pv : IsPseudoUnitary D) :
    ∃ E : C ≌ D, Nonempty E.functor.Monoidal ∧ E.functor.Additive ∧ E.functor.Linear ℂ ∧
      ∀ i, Nonempty (E.functor.obj (H.e i).rep ≅ (K.e i).rep) :=
  H.equivalence_of_presentations K (Gauge.presentation H (H.local_of_positive pu)).some
    (Gauge.presentation K (K.local_of_positive pv)).some

/-- The diagram reflection exists in every positive realization. -/
theorem reversing_of_positive (pu : IsPseudoUnitary C) :
    ∃ F : C ⥤ C, Nonempty F.Monoidal ∧ F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
      H.Reverses F := by
  obtain ⟨E,mo,add,lin,a⟩ := H.equivalence_of_positive H.reversed pu pu
  refine ⟨E.functor,mo,add,lin,inferInstance,fun c => ?_⟩
  have m := a (generator c)
  change Nonempty (E.functor.obj (H.gen c).rep ≅ (H.e (sigma (generator c))).rep) at m
  rw [sigma_generator] at m
  exact m

/-- A coherent order-two diagram symmetry of the positive realization. -/
theorem reversing_involution (pu : IsPseudoUnitary C)
    (kernel : TrivialKernel C) :
    ∃ (F : C ⥤ C) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
      H.Reverses F ∧ Nonempty (Diagram.Involution F) := by
  obtain ⟨F,⟨mo⟩,add,lin,eq,swap⟩ := H.reversing_of_positive pu
  exact ⟨F,mo,add,lin,eq,swap,H.involution kernel swap⟩

end CatLib.MoritaClassification.HeckeRules
