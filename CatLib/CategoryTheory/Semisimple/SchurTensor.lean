/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:17:16 +08:00
-/
module

public import CatLib.CategoryTheory.RetractFamily.NatTrans
public import CatLib.CategoryTheory.Semisimple.SchurComparison
public import CatLib.CategoryTheory.Semisimple.TensorComparison

/-! # Extending binary comparisons on Schur generators

For categories of projectors finite sums need not exist. A finite
resolution of each identity suffices to extend maps and isomorphisms
naturally in each variable.
-/

@[expose] public section
noncomputable section
namespace CatLib.SchurGenerators
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k I C D : Type*} [Field k] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] (d : SchurGenerators k I C)

theorem generates : RetractPres.Generates d.obj := by
  intro Y
  obtain ⟨n,a,p,q,e⟩ := d.generate Y
  exact ⟨n,a,⟨⟨p,q,e⟩⟩⟩

theorem exists_natIso (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (v : ∀ i, F.obj (d.obj i) ≅ G.obj (d.obj i)) :
    ∃ σ : F ≅ G, ∀ i, σ.hom.app (d.obj i) = (v i).hom := by
  apply d.generates.exists_natIso v
  intro i j f
  by_cases h : i = j
  · subst j
    obtain ⟨t,rfl⟩ := d.scalar_end i f
    simp
  · simp [d.orthogonal h f]

def extendIso (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (v : ∀ i, F.obj (d.obj i) ≅ G.obj (d.obj i)) : F ≅ G :=
  (d.exists_natIso F G v).choose

@[simp] theorem extendIso_hom_app (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (v : ∀ i, F.obj (d.obj i) ≅ G.obj (d.obj i)) (i : I) :
    (d.extendIso F G v).hom.app (d.obj i) = (v i).hom :=
  (d.exists_natIso F G v).choose_spec i

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- A natural isomorphism comparing the binary products, with prescribed
values on all pairs of generators. -/
def tensorComparison (v : ∀ i j, F.obj (d.obj i) ⊗ F.obj (d.obj j) ≅ F.obj (d.obj i ⊗ d.obj j)) :
    curriedTensorPre F ≅ curriedTensorPost F :=
  d.extendIso (curriedTensorPre F) (curriedTensorPost F) fun i =>
    d.extendIso (F ⋙ tensorLeft (F.obj (d.obj i))) (tensorLeft (d.obj i) ⋙ F) (v i)

@[simp] theorem tensorComparison_hom_app
    (v : ∀ i j, F.obj (d.obj i) ⊗ F.obj (d.obj j) ≅ F.obj (d.obj i ⊗ d.obj j)) (i j : I) :
    ((d.tensorComparison F v).hom.app (d.obj i)).app (d.obj j) = (v i j).hom := by
  simp [tensorComparison]

end CatLib.SchurGenerators
