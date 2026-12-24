/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:22:40 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.LongExact

/-! # Vanishing with a relatively projective source

A section of the augmentation gives a primitive in every positive
degree by applying the remaining bar factors to that section.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Bar

variable {C : Type*} [Category* C] [Preadditive C] {G : C ⥤ C} (ε : G ⟶ 𝟭 C)
  {X N : C}

theorem primitive_of_section (s : X ⟶ G.obj X) (hs : s ≫ ε.app X = 𝟙 X)
    (n : ℕ) (f : term G (n+2) X ⟶ N) (hf : d ε (n+2) X ≫ f = 0) :
    d ε (n+1) X ≫ (power G (n+1)).map s ≫ f = f := by
  rw [d_succ, Preadditive.sub_comp, sub_eq_zero] at hf
  erw [← natural_assoc ε (n+1) s f, ← hf, ← assoc, ← (power G (n+2)).map_comp,
    hs, CategoryTheory.Functor.map_id, id_comp]

theorem isZero_of_section [IsSplitEpi (ε.app X)]
    (k : Type*) [CommRing k] [Linear k C] (N : C) {n : ℕ} (hn : 0 < n) :
    IsZero ((complex ε X k N).homology n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let P := augmented ε X
  let : Subsingleton ((complex ε X k N).homology (n+1)) := by
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨f, rfl⟩ := P.classOf_surjective k N (n+1) x
    rw [Augmented.classOf_eq_zero, Augmented.boundary_succ]
    exact ⟨_, primitive_of_section ε (section_ _) (IsSplitEpi.id _) n f.val f.property⟩
  exact ModuleCat.isZero_of_subsingleton _

variable {D : Type*} [Category* D] {L : D ⥤ C} {U : C ⥤ D} (a : L ⊣ U)

/-- The positive degree groups vanish for any relative projective.
The splitting suffices even without abelianness. -/
theorem isZero_of_projective (h : IsProjectiveRelativeTo U X)
    (k : Type*) [CommRing k] [Linear k C] (N : C) {n : ℕ} (hn : 0 < n) :
    IsZero ((complex a.counit X k N).homology n) := by
  let := (IsProjectiveRelativeTo.iff_split_counit a).mp h
  exact isZero_of_section a.counit k N hn

end Bar

end CatLib
