/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:14:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayerMembership
public import CatLib.FusionCategory.Frobenius.ShrinkingInertia

/-! # Extending points to a larger normalization -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open CatLib.Frobenius.External.Companion.Affine

variable {R k K E : Type} [CommRing R] [Field k] [Field K] [Field E] [Algebra k K]
    {L : IntermediateField k K} {D : Subring K} {P : NormalExtension R}

theorem extend_integral (le : D ≤ L.toSubring) [IsAlgClosed E]
    (ψ : normRing D L →+* E) :
    ∃ φ : integralClosure D K →+* E, ∀ a : normRing D L, φ ⟨a.val,a.property.2⟩ = ψ a := by
  let S := normRing D L
  let f := (Subring.subtype S).codRestrict (integralClosure D K) fun a => a.property.2
  let _ := (Subring.inclusion (norm_base le)).toAlgebra
  let _ := f.toAlgebra
  have : IsScalarTower D S (integralClosure D K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral S (integralClosure D K) := Algebra.IsIntegral.tower_top D
  exact extend_to_integral (R := S) (S := integralClosure D K)
    (fun _ _ h => Subtype.ext (congrArg (fun z : integralClosure D K => z.val) h)) ψ

theorem integral_image (j : P.S →+* K) (base : ∀ r : R, j (algebraMap R P.S r) ∈ D)
    (u : P.S) : IsIntegral D (j u) := by
  let _ := (j.comp (algebraMap R P.S)).toAlgebra
  let _ := ((j.comp (algebraMap R P.S)).codRestrict D base).toAlgebra
  have : IsScalarTower R D K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : P.S →ₐ[R] K := ⟨j,fun _ => rfl⟩
  exact ((Algebra.IsIntegral.isIntegral (R := R) u).map f).tower_top

end Arrangement
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

namespace Frame

variable (M : Frame A K) (Y : RootFrame P)

open IntermediateField

variable (hn : (n:AlgebraicClosure l) ≠ 0) {Q : Type} [Group Q] {π : A.degree.ker →* Q}
    {T : Set P.S} {m : ℕ} {y : Form n → Kˣ}

variable {L : IntermediateField (AlgebraicClosure l) K}

variable {D : Subring K} {E : Type} [Field E]

omit [Finite l] in
theorem nondegenerate (u : P.S →+* E) (inj : Injective (u ∘ Y.root)) :
    u (algebraMap (Base w l) P.S (divisor w l)) ≠ 0 := by
  let f := u.comp (algebraMap (Base w l) P.S)
  let _ := (f.comp C).toAlgebra
  have e : (aeval (R := l) (encode w (u ∘ Y.root))).toRingHom = f := by
    apply ringHom_ext
    · intro a
      exact aeval_C _ _
    intro i
    exact (aeval_X _ _).trans (congrFun (Y.encode_at u) i)
  exact fun h => ((distinct w _ (k := l)).mpr inj) ((DFunLike.congr_fun e _).trans h)

theorem distinct_image (d : Interior 𝕜 (M.x Y) D)
    (u : P.S →+* E) (φ : integralClosure D K →+* E)
    (eq : ∀ z : P.S, ∀ m : IsIntegral D (M.j z), u z = φ ⟨M.j z,m⟩) :
    Injective (u ∘ Y.root) := by
  intro i j e
  by_contra ne
  let z := Y.root i - Y.root j
  have m : M.j z ∈ D := by rw [show z = _ - _ from rfl,map_sub]; exact D.sub_mem (d.coords i) (d.coords j)
  have inv : (M.j z)⁻¹ ∈ D := by rw [show z = _ - _ from rfl,map_sub]; exact d.inverse i j ne
  let a : integralClosure D K := ⟨_,integral_mem m⟩
  let b : integralClosure D K := ⟨_,integral_mem inv⟩
  have one : a*b = 1 :=
    Subtype.ext (mul_inv_cancel₀ (by
      rw [show z = _ - _ from rfl,map_sub,sub_ne_zero]
      exact (M.inj.comp Y.injective).ne ne : M.j z ≠ 0))
  have zero : φ a = 0 := (eq z _).symm.trans ((map_sub u _ _).trans (sub_eq_zero.mpr e))
  apply zero_ne_one (α := E)
  rw [← map_one φ,← one,map_mul,zero,zero_mul]

end Frame
end Detectors

end CatLib.Frobenius.External.Companion.Specialization
