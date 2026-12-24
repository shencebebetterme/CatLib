/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:41:16 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import CatLib.CategoryTheory.Homological.Bar.RelativeLift

/-! # Exactness tested on the free objects of a comonad

FGS Lemma 2.16. The splitting criterion uses only the adjunction,
without assuming that the right adjoint is faithful or additive.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U)
local notation "G" => Adjunction.toComonad a

/-- The Hom test for `G`-exactness. -/
def ComonadExact (T : Comonad C) (S : ShortComplex C) : Prop :=
  ∀ (V : C) (b : T.obj V ⟶ S.X₂), b ≫ S.g = 0 → ∃ x, x ≫ S.f = b

namespace ComonadExact
variable {S : ShortComplex C}

/-- The map to the kernel of the second arrow splits after forgetting. -/
theorem split (h : ComonadExact (G) S) : IsSplitEpi (U.map S.toCycles) := by
  obtain ⟨x, hx⟩ := h S.cycles (a.counit.app _ ≫ S.iCycles)
    (by rw [assoc, S.iCycles_g, comp_zero])
  have eq : x ≫ S.toCycles = a.counit.app S.cycles := by
    rw [← cancel_mono S.iCycles, assoc, S.toCycles_i]
    exact hx
  refine IsSplitEpi.mk' ⟨a.unit.app _ ≫ U.map x, ?_⟩
  rw [assoc, ← U.map_comp, eq, a.right_triangle_components]

theorem of_split (h : IsSplitEpi (U.map S.toCycles)) : ComonadExact (G) S := by
  intro V b hb
  obtain ⟨x, hx⟩ := Bar.projective_free a (U.obj V) S.toCycles (S.liftCycles b hb)
  exact ⟨x, by rw [← S.toCycles_i, ← assoc, hx, S.liftCycles_i]⟩

theorem iff_split : ComonadExact (G) S ↔ IsSplitEpi (U.map S.toCycles) :=
  ⟨split a, of_split a⟩

theorem iff_factor [U.PreservesMonomorphisms] :
    ComonadExact (G) S ↔ ∃ t, t ≫ U.map S.f = U.map S.iCycles := by
  rw [iff_split]
  constructor
  · intro h
    exact ⟨section_ (U.map S.toCycles), by rw [← S.toCycles_i, U.map_comp, IsSplitEpi.id_assoc]⟩
  · rintro ⟨t, ht⟩
    exact IsSplitEpi.mk' ⟨t, by rw [← cancel_mono (U.map S.iCycles), assoc, ← U.map_comp,
      S.toCycles_i, id_comp, ht]⟩

theorem exact [U.Faithful] (h : ComonadExact (G) S) : S.Exact := by
  let := h.split a
  exact S.exact_iff_epi_toCycles.mpr (U.epi_of_epi_map inferInstance)

theorem of_allowable [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
    (h : S.Exact) (hf : Allowable U S.f) : ComonadExact (G) S :=
  of_split a (Augmented.split_toCycles S h hf)

end ComonadExact

namespace ComonadExact
variable [Preadditive D] [U.Additive] {S : ShortComplex C}

/-- The Hom test also holds for maps from arbitrary objects of the target. -/
theorem lift (h : ComonadExact (G) S) {V : D} (b : V ⟶ U.obj S.X₂) (hb : b ≫ U.map S.g = 0) :
    ∃ x, x ≫ U.map S.f = b := by
  have e : (a.homEquiv V S.X₂).symm b ≫ S.g = 0 := by
    apply (a.homEquiv V S.X₃).injective
    rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply, hb,
      a.homEquiv_unit, U.map_zero, comp_zero]
  let := h.split a
  obtain ⟨x, hx⟩ := Bar.projective_free a V S.toCycles (S.liftCycles _ e)
  have he : x ≫ S.f = (a.homEquiv V S.X₂).symm b := by
    rw [← S.toCycles_i, ← assoc, hx, S.liftCycles_i]
  exact ⟨a.homEquiv _ _ x, by rw [← a.homEquiv_naturality_right, he, Equiv.apply_symm_apply]⟩

theorem allowable (h : ComonadExact (G) S) (hg : Allowable U S.g) : Allowable U S.f := by
  obtain ⟨s, hs⟩ := hg
  obtain ⟨x, hx⟩ := h.lift a (𝟙 _ - U.map S.g ≫ s)
    (by rw [Preadditive.sub_comp, id_comp, assoc, hs, sub_self])
  exact ⟨x, by rw [hx, Preadditive.comp_sub, comp_id, ← assoc, ← U.map_comp, S.zero,
    U.map_zero, zero_comp, sub_zero]⟩

end ComonadExact

end CatLib
