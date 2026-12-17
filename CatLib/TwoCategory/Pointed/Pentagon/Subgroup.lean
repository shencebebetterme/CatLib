/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:48:30 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Normalization

/-! # Trivializing the restriction of a four-cocycle to a subgroup

The obstruction to subgroup multiplication is the restriction of
the fourth cohomology class. A trivialization keeps the cochain itself,
with its unit constraints, for constructing categorical operations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

/-- The normalized associator `j` on subgroup labels has pentagon defect
given by the ambient four-cochain restricted to `S`. -/
@[ext] structure Trivialization (π : G → G → G → G → A) (S : Subgroup G) where
  j : S → S → S → A
  normalized : IsNormalizedAssociator j
  boundary (a b c d : S) : π a b c d = fourCoboundary j a b c d

variable {π : G → G → G → G → A}

/-- Restrict a trivialization along a group map whose image lies in the subgroup. -/
def Trivialization.pullback {S : Subgroup G} (t : Trivialization π S) (f : H →* G)
    (T : Subgroup H) (h : ∀ a : T, f a ∈ S) :
    Trivialization (fun a b c d => π (f a) (f b) (f c) (f d)) T := by
  let r : T →* S := (f.comp T.subtype).codRestrict S h
  refine ⟨_, t.normalized.comap r, ?_⟩
  intro a b c d
  change π (r a) (r b) (r c) (r d) = _
  rw [t.boundary]
  simp only [fourCoboundary, map_mul]

/-- Vanishing of the restricted class is necessary and sufficient,
including strict normalization on subgroup triples. -/
theorem trivialization_iff {G A : Type u} [Group G] [CommGroup A]
    {π : G → G → G → G → A} (h : IsFourCocycle π) (n : Normalized π) (S : Subgroup G) :
    Nonempty (Trivialization π S) ↔ (pullback_cocycle h S.subtype).cohomologyClass = 0 := by
  rw [(pullback_cocycle h S.subtype).cohomologyClass_eq_zero_iff]
  constructor
  · rintro ⟨t⟩
    exact ⟨t.j,t.boundary⟩
  · rintro ⟨j,hj⟩
    have e : (fun a b c d : S => π a b c d) = fourCoboundary j :=
      funext fun a => funext fun b => funext fun c => funext fun d => hj a b c d
    obtain ⟨k,nk,hk⟩ := normalize_comparison j (e ▸ n.pullback S.subtype)
    exact ⟨⟨k,nk,fun a b c d => by rw [hk]; exact hj a b c d⟩⟩

end CatLib.TwoCategory.Pointed.Pentagon
