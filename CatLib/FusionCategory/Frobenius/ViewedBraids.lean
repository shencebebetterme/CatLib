/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:15:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MonodromyBraids
public import CatLib.FusionCategory.Frobenius.CommonCovering

/-! # Braid quotients on the open with the extra translation coordinate -/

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
open ColoredBraid Sphere MulOpposite
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι}
    {T : Reading (Colored (colorPerm w)) Q} (hn : 0 < n)
    (f : stabilizer w →* D)

def braids (f : stabilizer w →* D) : Reading (Configuration w) D where
  label q := op (f (configurationBraids w (op ((PathGeometry.Transport.based (basePoint w)).label q))))
  refl x := by simp [PathGeometry.Transport.refl]
  trans p q := by simp [PathGeometry.Transport.trans]

def returnMap (w : Fin n → ι) : C(Colored (colorPerm w),Configuration w) where
  toFun b := adjust _ b.val (mass _ (basePoint w))
  continuous_toFun := continuous_adjust.comp (continuous_subtype_val.prodMk continuous_const)

def viewed : Reading (Colored (colorPerm w)) D := (braids f).pull (returnMap w)

def start (hn : 0 < n) (w : Fin n → ι) : Colored (colorPerm w) :=
  slice _ hn (basePoint w)

def word (γ : Path (basePoint w) (basePoint w)) : stabilizer w :=
  configurationBraids w (op (FundamentalGroup.fromPath (.mk γ)))

theorem words (w : Fin n → ι) : Surjective (word (w := w)) := by
  intro b
  obtain ⟨a,rfl⟩ := (configurationBraids w).surjective b
  obtain ⟨a,rfl⟩ := op_surjective a
  obtain ⟨γ,rfl⟩ := FundamentalGroup.exists_loop a
  exact ⟨γ,rfl⟩

theorem walk_word (γ : Path (basePoint w) (basePoint w)) :
    walk (braids f) γ = f (word γ) := by
  change f (configurationBraids w (op ((PathGeometry.Transport.based _).along γ))) = _
  rw [PathGeometry.Transport.based_loop]
  rfl

theorem restore (b : Configuration w) : returnMap w (slice _ hn b) =
    adjust _ b (mass _ (basePoint w)) := adjust_twice hn _ _ _

theorem view_vertical (d : Path unit unit) :
    walk (viewed f) (d.map (vertical _ hn (basePoint w)).continuous) = 1 := by
  rw [← walk_refl (braids f) (basePoint w)]
  apply walk_ext (braids f)
  intro t
  exact (adjust_twice hn (basePoint w) _ _).trans (adjust_self _)

theorem view_slice (γ : Path (basePoint w) (basePoint w)) :
    walk (viewed f) (γ.map (slice _ hn).continuous) = f (word γ) := by
  rw [← walk_word]
  let a := basePoint w
  let M := mass (colorPerm w)
  let p : Path a a := {
    toFun t := adjust _ (γ t) (M a)
    continuous_toFun := continuous_adjust.comp (γ.continuous.prodMk continuous_const)
    source' := by rw [γ.source]; exact adjust_self a
    target' := by rw [γ.target]; exact adjust_self a }
  have s : walk (viewed f) (γ.map (slice _ hn).continuous) = walk (braids f) p :=
    walk_ext (braids f) (fun t => restore hn (γ t))
  rw [s]
  let H (s : I × I) := adjust _ (γ s.2)
    ((s.1.val : ℂ) * (M (γ s.2) - M a) + M a)
  have c : Continuous H := continuous_adjust.comp ((γ.continuous.comp continuous_snd).prodMk
    (((Complex.continuous_ofReal.comp continuous_fst.subtype_val).mul
      ((M.continuous.comp (γ.continuous.comp continuous_snd)).sub continuous_const)).add
        continuous_const))
  have sq : Fills (Path.refl a) γ p (Path.refl a) := by
    refine ⟨⟨H,c⟩,?_,?_,?_,?_⟩
    · intro t
      simp [H,a,M,adjust_self]
    · intro t
      simp [H,M,adjust_self]
    · intro t
      simp [H,p]
    · intro t
      simp [H,a,M,adjust_self]
  simpa only [walk_refl,one_mul,mul_one] using (square (braids f) sq).symm

theorem image_word (γ : Path (basePoint w) (basePoint w)) :
    braidImage hn T (word γ) = walk T (γ.map (slice _ hn).continuous) := by
  rw [braidImage,word,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  rfl

theorem view_surj (s : Surjective f) : Surjective (read (viewed f) (start hn w)) := by
  intro b
  obtain ⟨z,rfl⟩ := s b
  obtain ⟨γ,rfl⟩ := words w z
  exact ⟨op (FundamentalGroup.fromPath (.mk (γ.map (slice _ hn).continuous))),view_slice hn f γ⟩

theorem relative_view {Y G : Type} [TopologicalSpace Y] [Group G] [MulAction G Y]
    {q : Y → Colored (colorPerm w)} (C : IsQuotientCoveringMap q G) (π : G →* Q)
    (B : Bounds V (colorPerm w) m (record C π))
    (good : Good V (origin n).val) :
    (Specialization.Transport.loops C (pick C (start hn w))).ker.map (read (viewed f) (start hn w)) ≤
      (braidImage hn (record C π)).ker.map f := by
  rintro _ ⟨a,h,rfl⟩
  obtain ⟨a,rfl⟩ := op_surjective a
  obtain ⟨γ,rfl⟩ := FundamentalGroup.exists_loop a
  have one : walk (record C π) γ = 1 :=
    (congrArg π (show Specialization.Transport.loops C (pick C (start hn w))
      (op (FundamentalGroup.fromPath (.mk γ))) = 1 from h)).trans (map_one π)
  obtain ⟨u,d,hd⟩ := split hn (a := basePoint w) γ
  have e := square (record C π) hd
  have kill : walk (record C π) (d.map (vertical _ hn (basePoint w)).continuous) = 1 :=
    B.translation (translation hn (origin n).val d)
      (translation_shrinks hn (origin n).val good d)
  rw [one,walk_refl,kill,mul_one,mul_one] at e
  refine ⟨word u,(image_word hn u).trans e,?_⟩
  have r := square (viewed f) hd
  rw [view_vertical,walk_refl,view_slice,mul_one,one_mul] at r
  exact r

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
