/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:52:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.PoleTurns

/-! # All residue clusters are detected by actual disk twists
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open Shrinking Filter
open scoped unitInterval
variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ} {k : Type} [Field k]
    {j : k →+* IsLocalRing.ResidueField V}
    {A : Set (Fin n)} {a : Ordered n} {u : Punctured}
    {v : Fin n → k} {s : k}
open ArtinBraid hiding block
open BraidPadding Sphere Motion ColoredBraid MulOpposite
variable {ι : Type*} {w : Fin n → ι} {T : Reading (Colored (colorPerm w)) Q}
  (hn : 0 < n)

variable (w) in
def basedMotion (p : Path (origin n).val a) (h : Separated a A 0) : stabilizer w :=
  configurationBraids w (coloredLoop w ((p.trans (turn h)).trans p.symm))

theorem basedMotion_mem (p : Path (origin n).val a) (h : Separated a A 0) :
    basedMotion w p h ∈ twists (stabilizer w) := by
  change DiskTwist (basedMotion w p h).val
  rw [basedMotion,coloredLoop_braid,braid_trans,braid_trans,inverse_path]
  exact (turn_twist h).conjugate _

theorem basedMotion_image (p : Path (origin n).val a) (h : Separated a A 0) :
    IsConj (sumWalk hn T (turn h) (Path.refl unit)) (braidImage hn T (basedMotion w p h)) := by
  unfold braidImage basedMotion
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  let U := T.pull (slice (colorPerm w) hn)
  change IsConj _ (walk U (((p.trans (turn h)).trans p.symm).map
    (Intermediate.continuous_mark (colorPerm w))))
  rw [Path.map_trans,Path.map_trans,walk_trans,walk_trans,← Path.map_symm,walk_symm]
  exact isConj_iff.mpr ⟨_,rfl⟩

theorem Bounds.turn_image {b : Ordered n} (B : Bounds V (colorPerm w) m T) (good : Good V b)
    (h : Separated a A 0) (d : Path u u) :
    ∃ y ∈ twists (stabilizer w), IsConj (sumWalk hn T (turn h) d) (braidImage hn T y) := by
  have := PlaneConfiguration.pathConnectedSpace n
  let p := PathConnectedSpace.somePath (origin n).val a
  exact ⟨_,basedMotion_mem p h,(B.sum_conjugate hn good _ d).trans (basedMotion_image hn p h)⟩


/-- Directions needed at finite collisions and at infinity, with one
distinguished difference that detects the inertia generator. -/
inductive Shape (k : Type) [Field k] : Set (Form n) → (Form n → k) → Form n → Prop where
  | cluster {A : Set (Fin n)} {v : Fin n → k} {s : k} {e : Edge n}
      (C : Cluster A v s) (m : diff e ∈ vanishing A) :
      Shape k (vanishing A) (terms A v s) (diff e)
  | infinity {v : Fin n → k} {s : k} (e : Edge n) (C : Cluster univ v s) :
      Shape k (pole n) (terms univ v s) (diff e)

variable {Z : Set (Form n)} {c : Form n → k} {d : Form n}

theorem Shape.crosses {K : Type} [Field K] [Algebra k K] {x : Fin n → K}
    (q : Shape k Z c d) (h : AlgebraicIndependent k x) (pos : (n:k) ≠ 0) :
    Crosses (units h pos) Z d := by
  refine ⟨none,Units.ext rfl,?_⟩
  cases q with
  | cluster C m => exact fun e => (by simpa [vanishing,diff] using e.mp m)
  | infinity => simp [pole,diff]

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] [Algebra (W p k) ℂ]
  (W₀ : WittPlace p k)

omit [CharP k p] [PerfectRing k p] in
theorem Shape.turn (q : Shape k Z c d)
    (B : Bounds W₀.V (colorPerm w) m T) (good : Good W₀.V (origin n).val) :
    ∃ (b : Space n) (γ : Path b b), ShrinksTo W₀.V W₀.j Z c γ ∧ Once γ d ∧
      ∃ y ∈ twists (stabilizer w),
        IsConj (walk T (γ.map (forget _).continuous)) (braidImage hn T y) := by
  cases q with
  | @cluster A v s e C m =>
    obtain ⟨a,ha,red⟩ := W₀.separated C
    let t := W₀.representative s
    let u : Punctured := ⟨_,t.nz C.sum⟩
    exact ⟨_,turned hn ha u,turn_shrinks_to hn ha C red t,turn_once hn ha m,
      B.turn_image hn good ha (Path.refl u)⟩
  | @infinity v s e C =>
    obtain ⟨a,ha,red⟩ := W₀.separated C
    let t := W₀.representative s
    let u : Punctured := ⟨_,t.nz C.sum⟩
    exact ⟨_,withSum hn (turn (all_inside a)) (revolve u),
      pole_shrinks_to hn C red t,pole_once hn e,B.turn_image hn good _ (revolve u)⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
