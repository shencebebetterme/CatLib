/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:46:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedCoordinates
public import CatLib.FusionCategory.Frobenius.AffineInterpolation

/-! # Transverse collisions on the configuration chart

Multiply just the selected roots by the parameter. At one we get a
configuration of distinct roots and at zero just the selected roots
coincide. Differences of selected roots have simple zeros.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]

structure Slopes (n : ℕ) (k : Type) [Field k] where
  z : Fin n → k
  injective : Function.Injective z
  nz : ∀ i, z i ≠ 0

theorem slopes [Finite k] (h : n < Nat.card k) : Nonempty (Slopes n k) := by
  let := Fintype.ofFinite k
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (n+1)) (β := k)
    (by simpa using h)
  exact ⟨⟨fun i => f i.succ - f 0,
    fun i j eq => Fin.succ_injective _ (f.injective (sub_left_inj.mp eq)),
    fun i => sub_ne_zero.mpr (f.injective.ne (Fin.succ_ne_zero i))⟩⟩

namespace Slopes
variable (u : Slopes n k) (s : Set (Fin n)) (w : Fin n → I)

def line (i : Fin n) : k[X] := if i ∈ s then C (u.z i)*X else C (u.z i)

theorem at_one (i : Fin n) : aeval (1:k) (u.line s i) = u.z i := by
  by_cases h : i ∈ s <;> simp [line,h]

theorem at_zero (i : Fin n) : aeval (0:k) (u.line s i) = 0 ↔ i ∈ s := by
  by_cases h : i ∈ s <;> simp [line,h,u.nz]

theorem difference {i j : Fin n} (a : i ∈ s) (b : j ∈ s) :
    u.line s i - u.line s j = C (u.z i - u.z j) * X := by
  simp [line,a,b,sub_mul]

def curve : Coord w → k[X] := encode w (u.line s)

theorem good : MvPolynomial.aeval (u.curve s w) (divisor w k) ≠ 0 := by
  have p : (aeval (R := k) (1:k)).toRingHom ∘ u.line s = u.z := funext (u.at_one s)
  have e := encode_map w (u.line s) (aeval (R := k) (1:k)).toRingHom
  rw [p] at e
  intro hn
  apply (distinct (k := k) w u.z).mpr u.injective
  rw [← pullback_value (1:k) (f := u.curve s w) (fun i => (congrFun e i).symm),hn,map_zero]

variable {w} {P : NormalExtension (Base w k)} (Y : RootFrame P)

theorem lift [IsAlgClosed L] (j : k[X] →+* L) :
    ∃ y : P.S →+* L, y ∘ Y.root = j ∘ u.line s ∧
      ∀ r, y (algebraMap (Base w k) _ r) = j (MvPolynomial.aeval (u.curve s w) r) := by
  obtain ⟨y,e,h⟩ := Y.lift_tuple (j.comp C) (j ∘ u.line s)
  have a : y.comp (algebraMap (Base w k) P.S) =
      j.comp (MvPolynomial.aeval (u.curve s w)).toRingHom := by
    rw [h,encode_map]
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [MvPolynomial.eval₂Hom_C,algebraMap_eq]
    intro i
    simp [MvPolynomial.eval₂Hom_X',curve]
  exact ⟨y,e,DFunLike.congr_fun a⟩

end Slopes
end CatLib.Frobenius.External.Companion.ColoredCoordinates
