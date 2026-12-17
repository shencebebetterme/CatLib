/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:14:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Reconstruction.Antipode
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import CatLib.TensorCategory.SubquotientTensor

/-! # Exactness of right exact strong monoidal functors

The evaluation pairings turn an epimorphism on duals into a monomorphism
on the original objects. For tensor categories a nonzero object evaluates
epimorphically onto the simple unit, so such functors are also faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [MonoidalPreadditive C] [MultiringCategory k C]

section
/- Right tensoring preserves epimorphisms, e.g. in any closed symmetric category.
Duals in the target outside the essential image are unnecessary. -/
variable [Abelian D] [Linear k D] [MonoidalCategory D]
    [∀ Z : D, (tensorRight Z).PreservesEpimorphisms] [MonoidalPreadditive D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesFiniteColimits F]

omit [Abelian D] [Linear k D] [MonoidalPreadditive D] [F.Additive] in
include k in
/-- A right exact strong monoidal functor from a rigid source preserves
monomorphisms if right tensoring in the target preserves epimorphisms. -/
theorem preservesMonomorphisms_of_rightExactMonoidal_of_tensorRight : F.PreservesMonomorphisms := by
  constructor
  intro X Y f _
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  let : Epi (fᘁ) := (rightDual_shortExact k S hs).epi_g
  let cap (X : C) := (mapExactPairing F X (Xᘁ)).evaluation'
  have dinatural : F.map (fᘁ) ▷ F.obj X ≫ cap X = F.obj (Yᘁ) ◁ F.map f ≫ cap Y := by
    change F.map (fᘁ) ▷ F.obj X ≫ μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F =
      F.obj (Yᘁ) ◁ F.map f ≫ μ F _ _ ≫ F.map (ε_ Y (Yᘁ)) ≫ η F
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
      rightAdjointMate_comp_evaluation]
  constructor
  intro Z a b eq
  apply FiberEnd.eq_of_evaluation (mapExactPairing F X (Xᘁ))
  apply (cancel_epi ((tensorRight Z).map (F.map (fᘁ)))).mp
  change F.map (fᘁ) ▷ Z ≫ F.obj (Xᘁ) ◁ a ≫ cap X = F.map (fᘁ) ▷ Z ≫ F.obj (Xᘁ) ◁ b ≫ cap X
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, dinatural, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, eq]

omit [Linear k D] [MonoidalPreadditive D] in
include k in
/-- It therefore takes short exact sequences to short exact sequences. -/
theorem shortExact_of_rightExactMonoidal_of_tensorRight (S : ShortComplex C) (h : S.ShortExact) :
    (S.map F).ShortExact := by
  let := preservesMonomorphisms_of_rightExactMonoidal_of_tensorRight k F
  let := h.mono_f
  obtain ⟨he,hp⟩ := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp
    (inferInstanceAs (PreservesFiniteColimits F)) S h
  exact ShortComplex.ShortExact.mk' he (F.map_mono _) hp

/-- For tensor categories, right exactness and linearity of a strong monoidal
functor suffice for EGNO's faithfulness and short exact sequence axioms. -/
theorem isTensorFunctor_of_rightExactMonoidal_of_tensorRight [Simple (𝟙_ C)] [F.Linear k]
    (nz : ¬ IsZero (𝟙_ D)) : IsTensorFunctor k F := by
  let := preservesMonomorphisms_of_rightExactMonoidal_of_tensorRight k F
  let : F.Faithful := faithful_of_detects_zero F fun X z => by
    by_contra hx
    let := (coevaluation_mono_evaluation_epi X (Xᘁ : C) (fun eq => hx ((IsZero.iff_id_eq_zero X).2 eq))).2
    have zt := ((tensorLeft (F.obj (Xᘁ))).map_isZero z).of_iso (Functor.Monoidal.μIso F (Xᘁ) X).symm
    exact nz ((IsZero.of_epi (F.map (ε_ X (Xᘁ))) zt).of_iso (Functor.Monoidal.εIso F))
  exact { (inferInstance : F.Faithful), (inferInstance : F.Linear k) with
    exactSeq := shortExact_of_rightExactMonoidal_of_tensorRight k F }

end

variable [Abelian D] [Linear k D] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesFiniteColimits F]

omit [Abelian D] [Linear k D] [MonoidalPreadditive D] [F.Additive] in
include k in
/-- A right exact strong monoidal functor between rigid categories preserves monomorphisms. -/
theorem preservesMonomorphisms_of_rightExactMonoidal : F.PreservesMonomorphisms :=
  preservesMonomorphisms_of_rightExactMonoidal_of_tensorRight k F

omit [Linear k D] [MonoidalPreadditive D] in
include k in
/-- A right exact strong monoidal additive functor between rigid categories is exact. -/
theorem shortExact_of_rightExactMonoidal (S : ShortComplex C) (h : S.ShortExact) :
    (S.map F).ShortExact :=
  shortExact_of_rightExactMonoidal_of_tensorRight k F S h

/-- A right exact linear strong monoidal functor to a nonzero rigid category
is a tensor functor. -/
theorem isTensorFunctor_of_rightExactMonoidal [Simple (𝟙_ C)] [F.Linear k]
    (nz : ¬ IsZero (𝟙_ D)) : IsTensorFunctor k F :=
  isTensorFunctor_of_rightExactMonoidal_of_tensorRight k F nz

end CatLib
