/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:54:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TranslationLoops

/-! # Radial contractions through nonvanishing configurations -/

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
open scoped unitInterval
variable {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ}

open Shrinking Filter

abbrev Radius := ↥(Ioc (0 : ℝ) 1)

def radius (j : ℕ) : Radius :=
  ⟨1/(j+1),by positivity,(div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr (by simp)⟩

def initial : Radius := ⟨1,zero_lt_one,le_rfl⟩

def towards : Ultrafilter ℕ := Ultrafilter.of atTop

theorem radius_limit : Tendsto (fun j => (radius j).val) (towards : Filter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)

def radial (d : I → ℂ) (r : Radius) (t : I) : ℂ := r.val * d t

theorem radial_ne {d : I → ℂ} (ne : ∀ t, d t ≠ 0) (r : Radius) (t : I) :
    radial d r t ≠ 0 := mul_ne_zero (by exact_mod_cast r.2.1.ne') (ne t)

theorem radial_limit {d : I → ℂ} (h : Continuous d) :
    Converges towards (fun j => radial d (radius j)) 0 := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  intro s
  apply squeeze_zero_norm (a := fun j => (radius j).val * B)
  · intro i
    change ‖radial d (radius i) (s i)‖ ≤ _
    rw [radial,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radius i).2.1]
    exact mul_le_mul_of_nonneg_left (hB _ (mem_univ _)) (radius i).2.1.le
  simpa using radius_limit.mul_const B

theorem contract {b : Space n} {γ : Path b b} {Z : Set (Form n)}
    (F : Radius → I → Space n)
    (cont : Continuous (fun u : Radius × I => F u.1 u.2))
    (closed : ∀ r, F r 1 = F r 0) (eq : ∀ t, F initial t = γ t)
    (h : Direction towards V (fun i => F (radius i)) Z) : Shrinks V Z γ := by
  have paths : PathConnectedSpace Radius := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioc (𝕜 := ℝ) _ _).isPathConnected ⟨1,initial.property⟩)
  let d (r : Radius) : Path (F r 0) (F r 0) :=
    ⟨⟨F r,cont.comp (continuous_const.prodMk continuous_id)⟩,rfl,closed r⟩
  refine ⟨ℕ,towards,fun j => F (radius j) 0,fun j => d (radius j),h,fun j => ?_⟩
  let a := PathConnectedSpace.somePath initial (radius j)
  let r : Path b (F (radius j) 0) :=
    { toFun t := F (a t) 0
      continuous_toFun := cont.comp (a.continuous.prodMk continuous_const)
      source' := by rw [a.source,eq,γ.source]
      target' := by rw [a.target] }
  let U : C(I × I,Space n) := ⟨fun s => F (a s.1) s.2,
    cont.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨r,U,fun _ => rfl,fun t => ?_,fun t => ?_,fun t => closed (a t)⟩
  · change F (a 1) t = F (radius j) t
    rw [a.target]
  change F (a 0) t = γ t
  rw [a.source,eq]

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
