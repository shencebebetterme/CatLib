/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:50:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CircularPencils
public import CatLib.FusionCategory.Frobenius.ViewedBraids

/-! # Orders on the translation factor and on the braid factor -/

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
open ColoredBraid Sphere Motion
variable {ι : Type*} {w : Fin n → ι} {T : Reading (Colored (colorPerm w)) Q} {hn : 0 < n}

open ArtinBraid BraidPadding Disk Disk.Intervals

structure Orders (hn : 0 < n) (w : Fin n → ι) (m : ℕ)
    (T : Reading (Colored (colorPerm w)) Q) : Prop where
  mass : ∀ p : Path unit unit,
    walk T (p.map (vertical _ hn (basePoint w)).continuous) ^ m = 1
  twist : ∀ b ∈ twists (stabilizer w), braidImage hn T b ^ m = 1

theorem Orders.of_twists (hn : 0 < n) (good : Good V (origin n).val)
    (kill : ∀ {b : Space n} (γ : Path b b) {Z}, Shrinks V Z γ →
      walk T (γ.map (forget _).continuous) ^ m = 1) : Orders hn w m T :=
  ⟨fun p => kill (translation hn (origin n).val p)
    (translation_shrinks hn (origin n).val good p),twist_orders hn T good kill⟩

theorem view_orders (hn : 0 < n) (f : stabilizer w →* Q)
    (e : ∀ b ∈ twists (stabilizer w), f b ^ m = 1) :
    Orders hn w m (viewed f) := by
  refine ⟨fun p => by rw [view_vertical,one_pow],?_⟩
  intro b hb
  obtain ⟨γ,rfl⟩ := words w b
  rw [image_word,view_slice]
  exact e _ hb

def horizontalMap (hn : 0 < n) (w : Fin n → ι) : C(Ordered n,Colored (colorPerm w)) :=
  ⟨fun a => slice (colorPerm w) hn (Intermediate.mark (colorPerm w) a),
    (slice _ hn).continuous.comp (Intermediate.continuous_mark _)⟩

theorem Orders.disks (h : Orders hn w m T) :
    DiskOrders (T.pull (horizontalMap hn w)) m := by
  intro a A c e
  have := PlaneConfiguration.pathConnectedSpace n
  let p := PathConnectedSpace.somePath (origin n).val a
  let l := (p.trans (turn e)).trans p.symm
  have twist : configurationBraids w (coloredLoop w l) ∈ twists (stabilizer w) := by
    change DiskTwist (configurationBraids w (coloredLoop w l)).val
    rw [coloredLoop_braid]
    apply (disk_iff_round _).mpr
    exact ⟨a,A,c,e,braid p,by unfold l; rw [braid_trans,braid_trans,inverse_path]⟩
  have t := h.twist _ twist
  rw [braidImage,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] at t
  let U := T.pull (horizontalMap hn w)
  change walk U l ^ m = 1 at t
  simpa only [l,walk_trans,walk_symm,conj_pow,mul_inv_eq_one,mul_eq_left] using t

theorem join_unit (z : Punctured) : Joined z unit := by
  refine ⟨⟨⟨fun s => ⟨Complex.exp ((1 - (s.val:ℂ)) * Complex.log z.val),
    Complex.exp_ne_zero _⟩,Continuous.subtype_mk (by fun_prop) _⟩,?_,?_⟩⟩
  · exact Subtype.ext (by simp [Complex.exp_log z.2])
  exact Subtype.ext (by simp [unit])

theorem Orders.translations (h : Orders hn w m T) {z : Punctured} (p : Path z z) :
    walk T (p.map (vertical _ hn (basePoint w)).continuous) ^ m = 1 := by
  obtain ⟨r⟩ := (join_unit z).symm
  simpa only [Path.map_trans,walk_trans,← Path.map_symm,walk_symm,conj_pow,
    mul_inv_eq_one,mul_eq_left] using h.mass ((r.trans p).trans r.symm)

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
