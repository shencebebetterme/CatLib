/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:56:19 +08:00
-/
module

public import CatLib.TensorCategory.Center.EndExistence
public import CatLib.TensorCategory.Center.EndCrossing
public import CatLib.CategoryTheory.Monoidal.RelativeCenterSupported
public import CatLib.TensorCategory.SubquotientTensor

/-! # A relative induction end (EGNO 7.17.6)

For an inclusion C ⊆ D the second dual in the proof of Lagrange's theorem
is described by half-braidings tested only on C. Its induction end represents
families X ⊗ U ⟶ U ⊗ V natural in U ∈ C. As in 7.13.8, evaluation on one
generator suffices for finite-dimensionality.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]


variable (P) in
/-- Tensoring from the left, tested on the full monoidal subcategory. -/
def left : D ⥤ P.FullSubcategory ⥤ D :=
  tensoringLeft D ⋙ (Functor.whiskeringLeft _ _ _).obj P.ι

/-- Universal evaluation of the end at a fixed V. -/
structure Presentation (P : ObjectProperty D) [P.IsMonoidal] (V : D) where
  /-- The underlying object of induction. -/
  obj : D
  /-- Components of the universal natural transformation. -/
  ev : P.ι ⋙ tensorLeft obj ⟶ P.ι ⋙ tensorRight V
  /-- The representing property. -/
  bij : ∀ A : D, Function.Bijective (fun f : A ⟶ obj => (left P).map f ≫ ev)

variable {V : D} (p : Presentation P V)

/-- The representing Hom bijection. -/
def homEquiv (A : D) : (A ⟶ p.obj) ≃ (P.ι ⋙ tensorLeft A ⟶ P.ι ⋙ tensorRight V) :=
  Equiv.ofBijective _ (p.bij A)

theorem homEquiv_app {A : D} (f : A ⟶ p.obj) (T : P.FullSubcategory) :
    (homEquiv p A f).app T = f ▷ T.obj ≫ p.ev.app T := rfl

theorem homEquiv_precomp {A B : D} (f : A ⟶ B) (g : B ⟶ p.obj) :
    homEquiv p A (f ≫ g) = (left P).map f ≫ homEquiv p B g :=
  (congrArg (· ≫ p.ev) ((left P).map_comp f g)).trans (Category.assoc _ _ _)

end CatLib.RelativeEnd

namespace CatLib.RelativeEnd
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

include k in
/-- Relative ends exist without semisimplicity of either category. -/
theorem exists_end (V : D) :
    ∃ (E : D) (ev : F ⋙ tensorLeft E ⟶ F ⋙ tensorRight V),
      ∀ A : D, Function.Bijective (fun f : A ⟶ E =>
        Functor.whiskerLeft F ((tensoringLeft D).map f) ≫ ev) := by
  let L := tensoringLeft D ⋙ (Functor.whiskeringLeft _ _ _).obj F
  obtain ⟨Q, proj, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
  obtain ⟨S, _, sepS⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  have gen : GeneratesByFiniteSums S := fun X => ⟨_, _, FiniteRightAdjoint.epi_basisDesc k S X sepS⟩
  let G := F ⋙ tensorRight V
  let : FiniteDimensional k (L.obj Q ⟶ G) :=
    TensorPresentation.finiteDimensional_natTrans_of_generator k S gen (F ⋙ tensorLeft Q) G
  let : L.Linear k := {
    map_smul f r := NatTrans.ext (funext fun X => (tensorRight (F.obj X)).map_smul r f) }
  let : PreservesFiniteColimits L :=
    preservesFiniteColimits_of_evaluation _ fun X =>
      inferInstanceAs (PreservesFiniteColimits (tensorRight (F.obj X)))
  let h := FiniteRightAdjoint.representable_of_separator k L Q sep G
  let E := h.choose
  let t := h.choose_spec.some
  refine ⟨E, t.homEquiv (𝟙 E), fun A => ?_⟩
  have eq : (fun f : A ⟶ E => L.map f ≫ t.homEquiv (𝟙 E)) =
      (fun f : A ⟶ E => t.homEquiv f) := funext fun f => (t.homEquiv_eq f).symm
  change Function.Bijective (fun f : A ⟶ E => L.map f ≫ t.homEquiv (𝟙 E))
  rw [eq]
  exact t.homEquiv.bijective

end CatLib.RelativeEnd
