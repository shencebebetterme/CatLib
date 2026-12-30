/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:03:06 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ActionRelation
public import CatLib.CategoryTheory.Semisimple.SchurTensor

/-! # Extending an intertwiner specified on Schur generators -/

@[expose] public section
noncomputable section
namespace CatLib.SchurGenerators
open CategoryTheory Category ActionComparison
set_option backward.isDefEq.respectTransparency false

variable {I k C D : Type*} [Field k] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    {F : C ⥤ D} {U : C ⥤ C} {V : D ⥤ D}
    [F.Additive] [F.Linear k] [U.Additive] [U.Linear k] [V.Additive] [V.Linear k]
    {N : I → C} {M : I → D}

theorem intertwiner (d : SchurGenerators k I C) (hd : d.obj = N)
    (w : ∀ i, M i ≅ F.obj (N i))
    (v : ∀ i, V.obj (M i) ≅ F.obj (U.obj (N i))) :
    ∃ p : F ⋙ V ≅ U ⋙ F, ∀ i, step (w i) p = v i := by
  have ext := d.exists_natIso (F ⋙ V) (U ⋙ F)
  rw [hd] at ext
  obtain ⟨p,t⟩ := ext (fun i => (V.mapIso (w i)).symm ≪≫ v i)
  refine ⟨p,fun i => ?_⟩
  apply Iso.ext
  change V.map (w i).hom ≫ p.hom.app (N i) = _
  rw [t]
  simp

end CatLib.SchurGenerators
