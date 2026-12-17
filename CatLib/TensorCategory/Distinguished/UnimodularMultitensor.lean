/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:48:59 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.ProjectivePairing
public import CatLib.CategoryTheory.Abelian.ProjectiveYoneda

/-! # Unimodularity when the unit is decomposable

The distinguished object represents, on projectives, the dual of Hom out
of the unit. Requiring the unit itself to represent this functor expresses
unimodularity without assuming that the tensor unit is simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits

/-- The Nakayama duality at the tensor unit fixes the unit. See EGNO
6.5.7 for tensor categories and its use for multitensor categories in §7.20. -/
def IsUnimodularMultitensorCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    [FiniteMultitensorCategory k C] : Prop := Nonempty (Radford.Pairing k (𝟙_ C))

namespace Radford.Pairing
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]

/-- Uniqueness of the representing object on projectives. -/
theorem nonempty_iso {D V : C} (t : Pairing k D) (u : Pairing k V) : Nonempty (D ≅ V) := by
  let s (P : C) [Projective P] := (t.form P ≪≫ₗ (u.form P).symm).toEquiv
  obtain ⟨i, _⟩ := exists_iso_of_projective_yoneda s (fun P Q _ _ f g => by
    apply (u.form P).injective
    ext a
    change u.form P ((u.form P).symm _) a = u.form P (f ≫ (u.form Q).symm _) a
    rw [LinearEquiv.apply_symm_apply, u.natural, LinearEquiv.apply_symm_apply]
    exact t.natural f g a)
  exact ⟨i⟩

end Radford.Pairing

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FiniteTensorCategory k C]

/-- With simple unit, the projective-Hom formulation is precisely EGNO 6.5.7. -/
theorem isUnimodularMultitensorCategory_iff :
    IsUnimodularMultitensorCategory k C ↔ IsUnimodularCategory C := by
  refine ⟨?_, fun h => ⟨Radford.pairing k h⟩⟩
  rintro ⟨t⟩
  obtain ⟨D, hD⟩ := exists_distinguishedObject k C
  obtain ⟨i⟩ := (Radford.pairing k hD).nonempty_iso t
  obtain ⟨s, P, p, q, hp, hq⟩ := hD
  let := hq.projective
  let := hq.epi
  let := RingCategory.simpleUnit (C := C) k
  exact ⟨inferInstance, P, p, q ≫ i.hom, hp,
    isProjectiveCover_of_indecomposable k (hq.indecomposable k) _⟩

end CatLib
