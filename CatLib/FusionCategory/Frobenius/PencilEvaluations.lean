/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:53:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ClosedPencils
public import CatLib.FusionCategory.Frobenius.RatioFunctions

/-! # Transverse evaluations on a common braid cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Filter Mixed Mixed.Loops
open scoped unitInterval
variable {M} {hn : 0 < n} {b : Fin (n+1) → Form n}

theorem Controlled.samples (h : M.Controlled hn) (s : Spanning b) (i : Fin n)
    {U : Ultrafilter (Space n)} (g : Generic (U : Filter (Space n)) (fun a => ratios b a.val)) :
    ∃ γ : Space n → ℕ → C(I,M.Z),
      Sweep U towards (functions M.base).subtype (ratioRing M.base b)
        (fun a => ratios b a.val) γ i m ∧ ∀ a l, γ a l 0 = γ a l 1 := by
  let L (a : Space n) := (pencil s i a).some
  have cl (a : Space n) (j : ℕ) : ∃ l : C(I,M.Z), l 0 = l 1 ∧
      ∀ t : (L a).Tiny (radius j).val, M.base ∘ l = travel (many (Pencil.path t) m) := by
    by_cases e : (L a).Tiny (radius j).val
    · obtain ⟨l,r,q⟩ := h.closed e
      exact ⟨l,q,fun _ => r⟩
    exact ⟨ContinuousMap.const _ (Classical.arbitrary M.Z),rfl,fun t => (e t).elim⟩
  choose γ closed along using cl
  have ev (a : Space n) (j : Fin n) :
      ∀ᶠ l in (towards : Filter ℕ), ∀ t,
        ((ratioRing M.base b (X j)).val.comp (γ a l)) t = ratios b a.val j *
          (if j = i then (radius l).val * (round t : ℂ) ^ m else 1) := by
    filter_upwards [(L a).small] with l t
    intro u
    rw [ContinuousMap.comp_apply,ratioRing_X,ratioAt_apply]
    have eq : M.base (γ a l u) = Pencil.path t (round u ^ m) := congrFun (along a l t) u
    rw [eq]
    exact (L a).ratio _ (t.mul _).1 j
  refine ⟨γ,⟨g,fun c => ratioRing_C _ _ _,?_,?_⟩,closed⟩
  · intro a j
    apply limit_iff.mpr
    intro w
    by_cases e : j = i
    · subst j
      have u := radial_limit (d := fun t => (round t : ℂ)^m)
        (round.continuous.subtype_val.pow _) w
      have r := u.const_mul (ratios b a.val i)
      rw [mul_zero] at r
      rw [erase,ite_eq_left rfl]
      apply r.congr'
      filter_upwards [ev a i] with l v
      exact (by simpa [radial] using (v (w l)).symm)
    rw [erase,ite_eq_right e]
    apply tendsto_const_nhds.congr'
    filter_upwards [ev a j] with l v
    exact (by simpa [e] using (v (w l)).symm)
  intro a
  filter_upwards [ev a i] with l v
  exact winds m (c := ratios b a.val i * (radius l).val)
    (mul_ne_zero (div_ne_zero (nonzero _ _) (nonzero _ _))
      (Complex.ofReal_ne_zero.mpr (radius l).2.1.ne'))
    (fun t => by simpa [mul_assoc] using v t)

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
