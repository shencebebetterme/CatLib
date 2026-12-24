/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:16:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketThin

/-! # Forward and reverse actions on an image plane -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Extremal

variable {S : Finset ℕ} {p q i j k x y : S} {A : Finset S}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {M : S → End ℂ W} {I : Submodule ℂ W}

variable {E : S → Submodule ℂ W} {P Q : S → End ℂ W}

/-- Both orientations use the same image spaces. -/
structure Steps (P Q : S → End ℂ W) (E : S → Submodule ℂ W) : Prop where
  pq : ∀ j v, P j (Q j v) = v
  qp : ∀ j v, Q j (P j v) = v
  diff : ∀ j v, P j v - v ∈ E j

def Keeps (L : End ℂ W) (X : Submodule ℂ W) := ∀ v ∈ X, L v ∈ X

omit [FiniteDimensional ℂ W] in
theorem Steps.flip (s : Steps P Q E) : Steps Q P E := by
  refine ⟨s.qp,s.pq,fun j v => ?_⟩
  have h := s.diff j (Q j v)
  rwa [s.pq,← neg_sub (Q j v),Submodule.neg_mem_iff] at h

omit [FiniteDimensional ℂ W] in
theorem Steps.keeps (s : Steps P Q E) (i : S) : Keeps (P i) (E i) := by
  intro v hv
  simpa only [sub_add_cancel] using (E i).add_mem (s.diff i v) hv

theorem Steps.dimMap (s : Steps P Q E) (i : S) (X : Submodule ℂ W) :
    finrank ℂ (X.map (P i)) = finrank ℂ X := by
  refine Nat.le_antisymm (Submodule.finrank_map_le _ _) ?_
  have le : X ≤ (X.map (P i)).map (Q i) :=
    fun v hv => ⟨_,⟨v,hv,rfl⟩,s.qp i v⟩
  exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)

theorem Steps.same (s : Steps P Q E) (h : Keeps (P i) I) :
    I.map (P i) = I := by
  apply Submodule.eq_of_le_of_finrank_le _ (s.dimMap i I).ge
  rintro _ ⟨v,hv,rfl⟩
  exact h _ hv

theorem Steps.keeps_iff (s : Steps P Q E) : Keeps (P i) I ↔ Keeps (Q i) I := by
  constructor
  · intro h v hv
    obtain ⟨w,hw,rfl⟩ := (s.same h).ge hv
    rwa [s.qp]
  intro h v hv
  obtain ⟨w,hw,rfl⟩ := (s.flip.same h).ge hv
  rwa [s.pq]

theorem Thin.plane (h : Thin A E I) (s : Steps P Q E)
    (hx : x ∈ A) (move : ¬ Keeps (P x) I) :
    I ⊔ I.map (P x) = E x := by
  have lt : I < I ⊔ I.map (P x) := by
    refine lt_of_le_not_ge le_sup_left (fun sub => move ?_)
    exact fun v hv => sub (Submodule.mem_sup_right ⟨v,hv,rfl⟩)
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le (h.common x hx)
    rintro _ ⟨v,hv,rfl⟩
    exact s.keeps x v (h.common x hx hv)
  have := Submodule.finrank_lt_finrank_of_lt lt
  have := h.rank x hx
  have := h.line
  omega

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
