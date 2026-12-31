/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:02:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RotationalMonodromy
public import CatLib.FusionCategory.Frobenius.ConfigurationTwists

/-! # Based paths for conjugates of rotations at the real configuration -/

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
open ArtinBraid hiding block
open BraidPadding Sphere Motion ColoredBraid MulOpposite
open Path.Homotopic.Quotient renaming mk → pathClass

theorem first_separated (n d : ℕ) : Separated (origin n).val (block n 0 d) 0 := by
  intro i hi j hj
  have lt : i.val < j.val := lt_of_le_of_lt hi.2 (lt_of_not_ge fun h => hj ⟨Nat.zero_le _,h⟩)
  change ‖(i.val:ℂ) + 1 - 0‖ < ‖(j.val:ℂ) + 1 - 0‖
  rw [sub_zero,sub_zero,← Nat.cast_succ,← Nat.cast_succ,Complex.norm_natCast,Complex.norm_natCast]
  exact_mod_cast Nat.succ_lt_succ lt

theorem based_disk {b : GroupOn n} (h : DiskTwist b) :
    b = 1 ∨ ∃ (d : ℕ) (g : GroupOn n), b =
      g * braid (turn (first_separated n d)) * g⁻¹ := by
  obtain ⟨a,A,c,ha,g,rfl⟩ := (disk_iff_round b).mp h
  cases hd : A.ncard with
  | zero =>
    have : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp hd
    subst A
    left
    rw [turn_empty,mul_one,mul_inv_cancel]
  | succ d =>
    obtain ⟨hn,k,hk⟩ := turn_block ha hd
    have e := (artinLoops n).injective ((braid_origin _).trans (block_turn
      (show 0+d < n by omega)))
    obtain ⟨l,hl⟩ := turn_conjugate (block_separated n 0 d) (first_separated n d)
    right
    exact ⟨d,g*k*l,by rw [hk,← e,hl]; group⟩

local instance unordered_connected (n : ℕ) : PathConnectedSpace (Unordered n) :=
  unorderedPathConnected n

theorem connecting (b : GroupOn n) :
    ∃ (s : Equiv.Perm (Fin n)) (p : Path (origin n).val (relabel s (origin n).val)),
      braid p = b := by
  obtain ⟨γ,hγ⟩ : ∃ γ, pathClass γ = (artinLoops n b).unop.toPath := Quotient.exists_rep _
  obtain ⟨a,rfl⟩ := exists_strands γ
  refine ⟨PlaneConfiguration.labels a.endpoint,a.path.cast rfl (relabel_labels a.endpoint),?_⟩
  apply (artinLoops n).injective
  rw [braid_ext (p := a.path.cast rfl (relabel_labels a.endpoint)) (q := a.path) (fun _ => rfl),braid,MulEquiv.apply_symm_apply,
    (Transport.based (base n)).along_ext (p := a.path.map continuous_sort) (q := a.forget)
      (fun _ => rfl), Transport.based_loop,hγ]
  rfl

theorem inverse_path {a b : Ordered n} (p : Path a b) : braid p.symm = (braid p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← braid_trans,braid_homotopic (Path.Homotopic.symm_trans p),braid_refl]

theorem based_turn {b : GroupOn n} (h : DiskTwist b) (ne : b ≠ 1)
    (good : Good V (origin n).val) :
    ∃ (a : Ordered n) (A : Set (Fin n)) (ha : Separated a A 0)
        (p : Path (origin n).val a), Good V a ∧
      braid ((p.trans (turn ha)).trans p.symm) = b := by
  obtain ⟨d,g,e⟩ := (based_disk h).resolve_left ne
  obtain ⟨s,p,rfl⟩ := connecting g
  let a := relabel s (origin n).val
  let A := s ⁻¹' block n 0 d
  have ha : Separated a A 0 := fun i hi j hj => first_separated n d (s i) hi (s j) hj
  refine ⟨a,A,ha,p,good.relabel s,?_⟩
  rw [braid_trans,braid_trans,inverse_path,e]
  congr 2
  apply braid_ext
  intro t
  rw [← sort_relabel (turn (first_separated n d) t) s]
  apply congrArg sort
  apply Subtype.ext
  funext i
  change swivel a A 0 _ i = swivel (origin n).val (block n 0 d) 0 _ (s i)
  by_cases hi : s i ∈ block n 0 d
  · rw [swivel_of_mem _ (show i ∈ A from hi),swivel_of_mem _ hi]
    rfl
  rw [swivel_of_notMem _ (show i ∉ A from hi),swivel_of_notMem _ hi]
  rfl

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
