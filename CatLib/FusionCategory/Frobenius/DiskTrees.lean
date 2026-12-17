/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:49:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameTransport
public import CatLib.FusionCategory.Frobenius.DiskFrames
public import CatLib.FusionCategory.Frobenius.DiskTests

/-! # Four-valent components with arbitrary integer choices of disk frames

The two endpoint lifts may differ from the standard ones by independent
turns of the four disks. Only their equations on the two generators
need to be checked when comparing to a tree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid Sphere Boundary groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {K : Type} {n m l j k : ℕ} {w : Fin n → I}
    (τ : K ≃ I) {r : ℕ} (hr : 0 < r)
    (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (q : Ordered r 4 →* Colored r w)

/-- Recognition of a central four-point motion, on its two generators. -/
def Realized : Prop :=
  ∃ (o : Order w (τ ∘ joined a b d e)) (s t : Fin 4 → ℤ) (g : Colored r w),
    g * (slice r τ a b d e o (Four.zero r) * spin τ r a b d e o s) = q (Four.zero r) * g ∧
    g * (slice r τ a b d e o (Four.one r) * spin τ r a b d e o t) = q (Four.one r) * g

theorem Realized.compare (h : Realized τ a b d e q) :
    ∃ (o : Order w (τ ∘ joined a b d e)) (s t : Fin 4 → ℤ) (g : Colored r w),
      ∀ x, g * framed τ r a b d e o s t x = q x * g := by
  obtain ⟨o,s,t,g,h₀,h₁⟩ := h
  obtain ⟨z,y⟩ := framed_endpoints τ r a b d e o s t
  have eq : (MulAut.conj g).toMonoidHom.comp (framed τ r a b d e o s t) = q := by
    apply Four.hom_ext
    · rw [MonoidHom.comp_apply,z]
      exact mul_inv_eq_iff_eq_mul.mpr h₀
    · rw [MonoidHom.comp_apply,y]
      exact mul_inv_eq_iff_eq_mul.mpr h₁
  exact ⟨o,s,t,g,fun x => mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun eq x)⟩

variable [Fintype K] [Fintype I] (D : Clutching (Ordered r))

local notation "base" => orderedMap r w

/-- Purely group-theoretic comparison with the tree maps. -/
structure TreeComparison (w : Fin n → I) : Prop where
  cover : ∀ q : Ordered r 4 →* Colored r w, Slice D (orderedMap r w) q →
    ∃ (m l j k : ℕ) (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K),
      0 < m ∧ 0 < l ∧ 0 < j ∧ 0 < k ∧ Realized τ a b d e q
  meet : ∀ a b d e, Active (content w ∘ τ) a b d e →
    ∃ q : Ordered r 4 →* Colored r w, Slice D (orderedMap r w) q ∧
      Realized τ (letters a) (letters b) (letters d) (letters e) q

namespace TreeComparison
variable {τ D} (h : TreeComparison τ D w)

omit [Fintype I] in
include h hr in
theorem detects (hn : 3 ≤ n) {A : Rep.{0} ℂ (Colored r w)}
    (det : Detects D base A) (c : cocycles₁ A) (test : AllSlices τ r c) :
    H1π A c = 0 := by
  apply Boundary.colored D base hn (perm r (stabilizer w)) (ordered_range r w).ge det
  intro q hq
  obtain ⟨m,l,j,k,a,b,d,e,ha,hb,hd,he,eq⟩ := h.cover q hq
  obtain ⟨o,s,t,g,hg⟩ := eq.compare τ a b d e q
  exact change_order ((all_frames_iff τ r hr c).mp test a b d e ha hb hd he o s t) g hg

include h hr in
theorem semisimple {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (det : Detects D base (Rep.of σ.dual))
    (ss : (pull (Rep.of σ.dual) base).ρ.IsSemisimpleRepresentation) :
    SliceSemisimple τ σ := by
  let : FiniteDimensional ℂ (Rep.of σ.dual) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  intro a b d e he
  obtain ⟨q,hq,eq⟩ := h.meet a b d e he
  obtain ⟨o,s,t,g,hg⟩ := eq.compare τ _ _ _ _ q
  have hs := (conjugate_semisimple σ.dual _ q g hg).mpr (det.slice_semisimple ss hq)
  obtain ⟨z,y⟩ := framed_endpoints τ r _ _ _ _ o s t
  have hu := ((spin_frames τ r _ _ _ _ o s t).semisimple_iff hr _ z y σ.dual).mp hs
  obtain ⟨p,hp⟩ := slice_conjugate r τ rfl rfl rfl rfl
    (Classical.choice (active_order τ a b d e he)) o
  exact (conjugate_semisimple σ.dual _ _ p hp).mpr hu

end TreeComparison
end CatLib.Frobenius.Disk
