/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:36:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.ParabolicFamilies

/-! # Traces of a family with bounded local exponents

The nilpotence index is bounded by the rank, so unipotence survives every scalar extension. Apply algebraicity at a faithful complex point to obtain constant traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

open Axes Module Growth.Torus groupCohomology External Filter
variable {G D J : Type} [Group G] [Group.FG G] [Fintype D] [DecidableEq D] {S : Set G}

namespace GenericPoint
variable {A : Subalgebra ℂ (J → ℂ)} {f : A →+* ℂ} (B : MRep G D A)

theorem ext {M N : Matrix D D A}
    (h : ∀ t, (specialize A t).mapMatrix M = (specialize A t).mapMatrix N) : M = N :=
  Matrix.ext fun i j => Subtype.ext (funext fun t => congrArg (fun X => X i j) (h t))

omit [Group.FG G] in
theorem nilpotent (f : A →+* ℂ) (g : G)
    (h : ∀ j, IsNilpotent (linear (scalar (specialize A j) B) g - 1)) :
    IsNilpotent (linear (scalar f B) g - 1) := by
  let e : End ℂ (D → ℂ) ≃ₐ[ℂ] Matrix D D ℂ := LinearMap.toMatrixAlgEquiv'
  have a : (B g - 1) ^ finrank ℂ (D → ℂ) = 0 := by
    apply ext
    intro j
    rw [map_pow,map_sub,map_one,map_zero]
    apply e.symm.injective
    rw [map_pow,map_sub,map_one,map_zero]
    obtain ⟨m,hm⟩ := h j
    apply LinearMap.ker_eq_top.mp
    exact top_unique <| (LinearMap.ker_eq_top.mpr hm).symm.le.trans
      (End.ker_pow_le_ker_pow_finrank _ m)
  have b := (IsNilpotent.map (IsNilpotent.map (show IsNilpotent (B g - 1) from ⟨_,a⟩)
    f.mapMatrix) e.symm)
  rw [map_sub,map_one,map_sub,map_one] at b
  exact b

theorem traces [Countable J] [Infinite J] [IsDomain A] [Finite S]
    (rig : ∀ j, let R := linear (scalar (specialize A j) B); Parabolic S (Rep.of (R.linHom R)))
    (pow : ∀ g ∈ S, ∃ r : ℕ, 0 < r ∧ ∀ j,
      IsNilpotent (linear (scalar (specialize A j) B) (g ^ r) - 1)) (g : G) :
    ∃ c : ℂ, ∀ j, (scalar (specialize A j) B g).trace = c := by
  obtain ⟨f,hf⟩ := embedding A
  have h (x) (hx : x ∈ S) : QuasiUnipotent (linear (scalar f B)) x := by
    obtain ⟨r,hr,d⟩ := pow x hx
    exact ⟨r,hr,nilpotent B f _ d⟩
  have b : IsAlgebraic ℚ (f (B g).trace) := by
    rw [map_trace]
    change IsAlgebraic ℚ (scalar f B g).trace
    have h' := algebraic_character _ h (parabolic B hf rig) g
    rwa [← trace_matrices,matrices_linear] at h'
  obtain ⟨c,hc⟩ := constant hf b
  refine ⟨c,fun j => ?_⟩
  change ((specialize A j).mapMatrix (B g)).trace = c
  rw [← map_trace]
  exact hc j

end GenericPoint

end CatLib.Frobenius.Deformation
