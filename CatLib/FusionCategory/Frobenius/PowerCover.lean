/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:50:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerCompletion

/-! # Finite covers of the meridian power group

If a normal subgroup contains the whole conjugacy-stable set of
meridians, imposing their powers commutes with taking this cover.
The subgroup can be given by an injective map, so this applies to the
usual presentation of an ordered cover inside any colored cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open TwistQuotient Set

variable {G H F : Type} [Group G] [Group H] [Group F]
  {S : Set G} {T : Set H} {i : H →* G} {f : G →* F}

/-- The marked elements of the smaller group are exactly the lifts
of the marked elements of the larger group. -/
structure MarkedCover (i : H →* G) (f : G →* F) (T : Set H) (S : Set G) : Prop where
  inj : Function.Injective i
  image : i.range = f.ker
  lifts : i '' T = S
  conjugate : ∀ x ∈ S, ∀ y : G, y*x*y⁻¹ ∈ S

namespace MarkedCover

variable (h : MarkedCover i f T S)

include h

theorem trivial (x : G) (hx : x ∈ S) : f x = 1 := by
  rw [← h.lifts] at hx
  obtain ⟨t,_,rfl⟩ := hx
  exact show i t ∈ f.ker from h.image ▸ (show i t ∈ i.range from ⟨t,rfl⟩)

theorem maps (r : ℕ) :
    relations T (fun _ => r) ≤ (relations S (fun _ => r)).comap i := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,hx,rfl⟩
  change i (x^r) ∈ relations S (fun _ => r)
  rw [map_pow]
  have j : i x ∈ S := h.lifts ▸ mem_image_of_mem i hx
  exact Subgroup.subset_normalClosure ⟨_,j,rfl⟩

theorem relations_eq (r : ℕ) :
    (relations T (fun _ => r)).map i = relations S (fun _ => r) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (h.maps r)) ?_
  apply (Subgroup.closure_le _).mpr
  intro z hz
  obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := Group.mem_conjugatesOfSet_iff.mp hz
  obtain ⟨y,rfl⟩ := isConj_iff.mp e
  have a := h.conjugate x hx y
  rw [← h.lifts] at a
  obtain ⟨t,ht,b⟩ := a
  refine ⟨t^r,Subgroup.subset_normalClosure ⟨t,ht,rfl⟩,?_⟩
  rw [map_pow,b,conj_pow]

/-- The same labels on the quotient by the prescribed powers. -/
theorem quotient (r : ℕ) :
    ∃ (j : powerGroup T r →* powerGroup S r) (b : powerGroup S r →* F),
      Function.Injective j ∧ j.range = b.ker ∧
      (∀ x : H, j (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (i x)) ∧
      ∀ x : G, b (QuotientGroup.mk' _ x) = f x := by
  let N := relations T (fun _ => r)
  let M := relations S (fun _ => r)
  have hf : M ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,hx,rfl⟩
    change f (x^r) = 1
    rw [map_pow,h.trivial x hx,one_pow]
  let j : powerGroup T r →* powerGroup S r := QuotientGroup.map N M i (h.maps r)
  let b : powerGroup S r →* F := QuotientGroup.lift M f hf
  refine ⟨j,b,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · apply (injective_iff_map_eq_one _).mpr
    intro u
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
    change ((i x : G) : G ⧸ M) = 1 → (x : H ⧸ N) = 1
    rw [QuotientGroup.eq_one_iff,QuotientGroup.eq_one_iff]
    intro hx
    rw [show M = N.map i from (h.relations_eq r).symm] at hx
    obtain ⟨y,hy,e⟩ := hx
    exact h.inj e ▸ hy
  ext a
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective a
  constructor
  · rintro ⟨z,rfl'⟩
    rw [← rfl']
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    change i x ∈ f.ker
    rw [← h.image]
    exact ⟨x,rfl⟩
  · intro ha
    change a ∈ f.ker at ha
    rw [← h.image] at ha
    obtain ⟨x,rfl⟩ := ha
    exact ⟨QuotientGroup.mk' _ x,rfl⟩

end MarkedCover
end CatLib.Frobenius.External.Companion
