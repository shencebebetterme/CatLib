/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:43:40 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TensorAut

/-! # Rigidity of monoidal comparisons into an equivalence -/

@[expose] public section
namespace CatLib.TensorIdentityAut
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F H : C ⥤ D} [F.Monoidal] [H.Monoidal] [H.IsEquivalence]

/-- Comparing two monoidal isomorphisms into an equivalence leaves only
a tensor automorphism of the identity on the target. -/
theorem iso_eq [Subsingleton (TensorIdentityAut D)] (s t : F ≅ H)
    [s.hom.IsMonoidal] [t.hom.IsMonoidal] : s = t := by
  let : H.asEquivalence.functor.Monoidal := (inferInstance : H.Monoidal)
  apply Iso.ext
  apply NatTrans.ext
  funext X
  have h := difference_app H.asEquivalence s t X
  rw [Subsingleton.elim (difference _ _ _) 1, one_app, Category.comp_id] at h
  exact h

/-- The same uniqueness follows from triviality on the source. -/
theorem iso_eq_of_source [Subsingleton (TensorIdentityAut C)] (s t : F ≅ H)
    [s.hom.IsMonoidal] [t.hom.IsMonoidal] : s = t := by
  let : H.asEquivalence.functor.Monoidal := (inferInstance : H.Monoidal)
  let : Subsingleton (TensorIdentityAut D) :=
    ⟨fun x y => (transportEquiv H.asEquivalence).symm.injective (Subsingleton.elim _ _)⟩
  exact iso_eq s t

end CatLib.TensorIdentityAut
