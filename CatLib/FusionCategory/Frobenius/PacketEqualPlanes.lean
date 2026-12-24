/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:16:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketOrientedSteps

/-! # Crossing a moving end forces equal planes at two stationary marks -/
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

variable (h : Thin A E I) (s : Steps P Q E) (hx : x ∈ A) (move : ¬ Keeps (P x) I)
include h s hx move

theorem plane_before (hi : i ∈ A)
    (before : ∀ v ∈ I, P x v ∈ E i) : E x = E i := by
  have le : E x ≤ E i := by
    rw [← h.plane s hx move]
    apply sup_le (h.common i hi)
    rintro _ ⟨v,hv,rfl⟩
    exact before v hv
  have eq : E x = E i := by
    apply Submodule.eq_of_le_of_finrank_le le
    have lt : I < E x := by
      refine lt_of_le_not_ge (h.common x hx) (fun a => move ?_)
      exact fun v hv => a (s.keeps x _ (h.common x hx hv))
    have := Submodule.finrank_lt_finrank_of_lt lt
    have := h.rank i hi
    have := h.line
    omega
  exact eq

theorem equal_planes (fj : Keeps (P j) I) (fy : Keeps (P y) I)
    (cross : ∀ v ∈ I, P x (Q y (P j (Q x (P y v)))) ∈ E x) :
    (E x).map (P j) = (E x).map (P y) := by
  have gen := h.plane s.flip hx (fun k => move (s.keeps_iff.mpr k))
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [s.dimMap,s.dimMap])
  rintro _ ⟨v,hv,rfl⟩
  rw [← gen] at hv
  obtain ⟨a,ha,b,⟨t,ht,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  apply Submodule.add_mem
  · exact ⟨Q y (P j a),h.common x hx (s.keeps_iff.mp fy _ (fj _ ha)),s.pq _ _⟩
  obtain ⟨u,hu,rfl⟩ := (s.same fy).ge ht
  have e := s.flip.keeps x _ (cross u hu)
  rw [s.qp] at e
  exact ⟨_,e,s.pq _ _⟩

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
