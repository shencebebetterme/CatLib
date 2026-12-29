/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:25:00 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Strict
import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Actions given by equalities of endofunctors

Strict permutation actions on graded objects carry canonical comparison
maps. Keeping the equalities at functor level avoids any choice of
natural isomorphism or scalar lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G C : Type*} [Group G] [Category* C] (F : G → C ⥤ C)
    (one : F 1 = 𝟭 C) (mul : ∀ g h, F h ⋙ F g = F (g*h))

/-- For an endofunctor equal to the identity, monoidality of its
multiplication forces monoidality of its identity comparison. -/
theorem monoidal_idempotent {F : C ⥤ C} [MonoidalCategory C] [s : F.Monoidal]
    (e : F = 𝟭 C) (p : F ⋙ F = F) (m : (eqToHom p).IsMonoidal) : (eqToHom e).IsMonoidal := by
  apply isMonoidal_of_tensor
  subst F
  intro X Y
  have t := m.tensor X Y
  rw [comp_μ] at t
  let u := @μ C _ _ C _ _ (𝟭 C) s.toLaxMonoidal X Y
  change (u ≫ u) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ u at t
  rw [Category.comp_id,id_tensorHom_id,Category.id_comp] at t
  change u ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
  rw [Category.comp_id,id_tensorHom_id,Category.comp_id]
  apply (cancel_mono u).mp
  rw [Category.id_comp,t]

variable (k : Type*) [Field k] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [∀ g, (F g).Monoidal] [∀ g, (F g).Linear k]

@[instance_reducible] def tensorOfStrict (unit : (eqToHom one).IsMonoidal)
    (prod : ∀ g h, (eqToHom (mul g h)).IsMonoidal) :
    letI := ofStrict F one (fun g h => (mul g h).symm)
    TensorGroupAction k G C :=
  letI := ofStrict F one (fun g h => (mul g h).symm)
  { monoidal := fun g => inferInstanceAs (F g).Monoidal
    linear := fun g => inferInstanceAs ((F g).Linear k)
    mul_monoidal := fun g h => by
      rw [show (mulIso C g h).hom = _ from
        ofStrict_mulIso F one (fun g h => (mul g h).symm) g h]
      exact prod g h
    one_monoidal := by
      rw [show (oneIso G C).hom = _ from
        ofStrict_oneIso F one (fun g h => (mul g h).symm)]
      exact unit }

end CatLib.CategoricalGroupAction
