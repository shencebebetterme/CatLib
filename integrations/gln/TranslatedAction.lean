/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:19:29 +08:00
-/
import integrations.gln.ShiftedLetters
import Lean.Util.CollectAxioms

/-! # The Teichmüller action on every interval in a braid -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

variable {m : ProfiniteInt₃} {f : F2}

open Disk.Intervals
variable {a i j k : ℕ} {P : Type} [Group P] {s : ℕ → P}

variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] [T2Space P]

def Formula (m : ProfiniteInt₃) (f : F2) (n : ℕ) (s : ℕ → P) (α : P →ₜ* P) : Prop :=
  ∀ i < n-1, α (letters s n 0 i) = sa (ph _ f) (mu _ m) (letters s n 0) i

variable {α : P →ₜ* P} (u : IsGrothendieckTeichmullerPair m f)
    (h : Artin s n) (r : Formula m f n s α)
include u h r

theorem translate (ak : a+k+2 ≤ n) (ij : a+k+2 ≤ j) (jn : j ≤ n) :
    let g := split (fromRight h) f 0 a j
    g * α (letters s n a k) * g⁻¹ = sa (ph _ f) (mu _ m) (letters s n a) k := by
  have w := Tripod.five u
  have e := r (a+k) (by omega)
  let Y := letters s n 0 (a+k)
  have y : Y = letters s n a k := by unfold Y letters; rw [Nat.zero_add]
  let X := lp Y m
  have b : split (fromRight h) f 0 (a+k) (a+k+2) * α Y =
      X * split (fromRight h) f 0 (a+k) (a+k+2) := by
    have q := turn_eq h w (a := 0) (k := a+k) (by omega)
    rw [Nat.zero_add] at q
    unfold X Y
    rw [q,e]
    unfold sa tA ph
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
    rfl
  have t : Local (fromRight h) X (a+k) (a+k+2) := by
    unfold X
    rw [y]
    exact local_letter h ak m
  have p := Local.shift t (coherent h w) (a := a) (by omega) (by omega) ij jn b
  unfold X at p
  rw [y,turn_eq h w ak] at p
  dsimp only
  let z := ev (yy (letters s n a) k) (letters s n a k ^ 2) f
  change _ = z⁻¹ * lp (letters s n a k) m * z
  apply (mul_left_cancel (a := z))
  simp only [mul_assoc,mul_inv_cancel_left]
  simpa only [z,mul_assoc,mul_inv_cancel,mul_one] using congrArg (· * (split (fromRight h) f 0 a j)⁻¹) p

theorem acts (aj : a ≤ j) (jn : j ≤ n) :
    split (fromRight h) f 0 a j * α ((fromRight h).t a j) =
    lp ((fromRight h).t a j) m * split (fromRight h) f 0 a j := by
  let g := split (fromRight h) f 0 a j
  let l := letters s n a
  let M := (MulAut.conj g).toMonoidHom.comp α.toMonoidHom
  let L := sa (ph P f) (mu P m) l
  have b : ∀ i < j-a-1, M (l i) = L i := fun i hi =>
    translate u h r (by omega) (by omega) jn
  have q := Braids.map_om M b (j-a) (by omega)
  have d := (D3Of_holds w1_holds₂ dy (d2 d1) P (ph _ f) (mu _ m)
    (opP_holds m f ⟨u.der,u.two,u.three,u.bij⟩ _) (cabling_holds m f u _) _ _
      (relations h a)).2.2 (j-a) (by omega)
  have e : om l (j-a) = (fromRight h).t a j := by
    rw [show om l (j-a) = _ from disk h (by omega),Nat.add_sub_of_le aj]
  have t := q.trans d
  change M (om l (j-a)) = lp (om l (j-a)) m at t
  rw [e] at t
  exact mul_inv_eq_iff_eq_mul.mp t

end CatLib.Frobenius.Gln.Bands
