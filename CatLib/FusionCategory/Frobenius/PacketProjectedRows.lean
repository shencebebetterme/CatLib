/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:18:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketAdmissibleRows

/-! # Eliminating the common target while retaining every residual condition -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S : Finset ℕ} {p q i : S}
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W)
local notation "A" => active p q
local notation "Z" => deletedValues p q M
local notation "C" => testValues M (active p q)
local notation "N" => centered M i

def sharedErrors (p q : S) : Submodule ℂ W :=
  deletedValues p q M ⊓ ⨅ i ∈ active p q, deletedValues p q (centered M i)

def projectedRows (p q : S) :=
  (compatibleRows M p q (active p q)).map (LinearMap.fst ℂ W W)

theorem projected_iff {x : W} :
    x ∈ projectedRows M p q ↔ ∃ u ∈ deletedValues p q M, ∀ i ∈ active p q,
      M i x - x - u ∈ deletedValues p q (centered M i) := by
  constructor
  · rintro ⟨⟨y,u⟩,h,e⟩
    change y = x at e
    subst y
    exact ⟨u,h.1.1, (admissible_iff M).mp h.2⟩
  rintro ⟨u,hu,h⟩
  exact ⟨(x,u),⟨⟨hu,fun _ h k => (k h).elim⟩,(admissible_iff M).mpr h⟩,rfl⟩

theorem shared_iff (u : W) :
    (0,u) ∈ compatibleRows M p q (active p q) ↔ u ∈ sharedErrors M p q := by
  simp only [compatibleRows,Submodule.mem_inf,admissible_iff,sharedErrors,Submodule.mem_iInf]
  have e (i : S) : rowError M i (0,u) = -u := by
    change M i 0 - 0 - u = -u
    rw [map_zero,sub_zero,zero_sub]
  simp only [e,Submodule.neg_mem_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun _ t k => (k t).elim⟩,h.2⟩⟩

variable [FiniteDimensional ℂ W]

theorem projected_dimension :
    finrank ℂ (projectedRows M p q) + finrank ℂ (sharedErrors M p q) =
      finrank ℂ (rows M p q ∅) + (active p q).card * loss M p q +
        shiftSum M p q (active p q) := by
  let X := compatibleRows M p q (active p q)
  let F := LinearMap.fst ℂ W W
  let G := LinearMap.snd ℂ W W
  have ker : (X ⊓ LinearMap.ker F) ⊓ LinearMap.ker G = ⊥ := by
    apply bot_unique
    exact fun z h => Prod.ext (show z.1 = 0 from h.1.2) (show z.2 = 0 from h.2)
  have im : (X ⊓ LinearMap.ker F).map G = sharedErrors M p q := by
    ext u
    constructor
    · rintro ⟨⟨x,v⟩,⟨h,e⟩,rfl⟩
      change x = 0 at e
      subst x
      exact (shared_iff M v).mp h
    intro h
    exact ⟨(0,u),⟨(shared_iff M u).mpr h,rfl⟩,rfl⟩
  have d := dimension_map (X ⊓ LinearMap.ker F) G
  rw [im,ker,finrank_bot,add_zero] at d
  rw [← compatible_dimension M _ (Finset.Subset.refl _),d]
  exact dimension_map X F


end CatLib.Frobenius.External.Chord.PacketTest
