/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:50:42 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.JointFaithful
public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps
public import CatLib.FusionCategory.Unitarity.ModuleFunctorCategory

/-! # The norm on module transformations

Every separator attains the supremum over all objects. The same bound
can be tested on simple representatives alone.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction CStarCategory Limits TensorCategory
open scoped CategoryTheory.PiAbelian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
  [UFC C] [Abelian M] [Linear ℂ M] [Abelian N] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [LinearModuleCategory C M ℂ]
  [LinearModuleCategory C N ℂ] [CStarCategory M] [CStarCategory N] [DaggerAction C N]
  (sM : ∀ m : M, IsFiniteSemisimple m)
local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C M N)
variable {F G : (unitaryFunctor C M N).FullSubcategory}

theorem evaluationCStar_eq {P Q : M} (p : IsSeparator P) (q : IsSeparator Q) :
    evaluationCStar C N sM p = evaluationCStar C N sM q :=
  CStarCategory.toDaggerCategory_injective rfl

variable [FiniteAbelianCategory ℂ M]

theorem norm_app_le (a : F ⟶ G) (m : M) :
    letI := functorCStar C N sM
    norm (a.hom.hom.app m) ≤ norm a := by
  let := functorCStar C N sM
  exact norm_map_le (evaluate C N m) (evaluate_dagger C N m) a

theorem norm_app_separator (a : F ⟶ G) {P : M} (p : IsSeparator P) :
    letI := functorCStar C N sM
    norm (a.hom.hom.app P) = norm a := by
  let := functorCStar C N sM
  let := evaluate_faithful C N sM p
  exact norm_map_eq (evaluate C N P) (evaluate_dagger C N P) a

theorem norm_isGreatest (a : F ⟶ G) :
    letI := functorCStar C N sM
    IsGreatest (Set.range fun m => norm (a.hom.hom.app m)) (norm a) := by
  obtain ⟨P,_,p⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) ℂ
  exact ⟨⟨P,norm_app_separator sM a p⟩, by rintro r ⟨m,rfl⟩; exact norm_app_le sM a m⟩

/-- The representatives test the exact same norm bound. The formulation
includes the case when the source has no nonzero objects. -/
theorem norm_le_iff_simple (a : F ⟶ G) {r : ℝ} (hr : 0 ≤ r) :
    letI := functorCStar C N sM
    norm a ≤ r ↔ ∀ i : SimpleClass M, norm (a.hom.hom.app i.rep) ≤ r := by
  let := functorCStar C N sM
  let := FiniteAbelianCategory.finite_simples (C := M) (k := ℂ)
  let E : ∀ _ : SimpleClass M, U ⥤ N := fun i => evaluate C N i.rep
  let : (Functor.pi' (C := fun _ => N) E).Faithful := by
    constructor
    intro A B f g eq
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    let := (ModuleFunctor.additive_linear ℂ A.obj).1
    exact Semisimple.additive_natTrans_ext sM A.obj.toFunctor B.obj.toFunctor
      (fun i => congrFun eq i)
  exact norm_le_iff_forall (N := fun _ => N) E (fun i => evaluate_dagger C N i.rep) a hr

end CatLib.Unitary.Modules
