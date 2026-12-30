/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:32:02 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Products

/-! # Coordinates of multiplicity-free fusion trees

For a fusion rule with at most one slot per vertex, the allowed right paths
`a ⊗ (b ⊗ c → y) → d` form a basis of the degree-`d` fiber. Iterated
contraction reads the coefficient of any such path.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib.FusionChannels

namespace CatLib.FusionMultiplicity.Rules

variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] (N : Rules I Unit)
local notation "L" => GradedVec.line k

/-- The coordinate functional of the canonical generator of a homogeneous line. -/
def lineCoord (a : I) : Fiber (L a) a →ₗ[k] k := LinearMap.proj ⟨rfl⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem lineCoord_one (a : I) : lineCoord a (lineOne (k := k) a) = 1 := rfl

omit [Fintype I] [DecidableEq I] in
theorem lineCoord_smul (a : I) (u : Fiber (L a) a) : lineCoord a u • lineOne a = u := by
  funext p
  change u ⟨rfl⟩ * 1 = u p
  rw [mul_one]

/-- Extend a coordinate on the degree-`a` fiber by zero in every other degree. -/
def atDegree {X : GradedVec k I} {a : I} (u : Fiber X a →ₗ[k] k)
    (i : I) : Fiber X i →ₗ[k] k := if h : i = a then h.symm ▸ u else 0

section Contract
variable {M : Type} [Fintype M] [DecidableEq M] (N : Rules I M)

/-- Evaluate `f ⊗ g` on the summand of `X ⊗ Y` indexed by `(a,b;c)`, for every
multiplicity index, and return zero on the other summands. -/
def contract {X Y : GradedVec k I} (a b c : I) (f : Fiber X a →ₗ[k] k)
    (g : Fiber Y b →ₗ[k] k) : Fiber (N.tensor X Y) c →ₗ[k] k :=
  N.desc X Y c fun i j _ => (atDegree f i).smulRight (atDegree g j)

theorem contract_pure {X Y : GradedVec k I} {a b c : I} {u : M} (h : N.allows a b c u)
    (f : Fiber X a →ₗ[k] k) (g : Fiber Y b →ₗ[k] k) (x : Fiber X a) (y : Fiber Y b) :
    N.contract a b c f g (N.pure X Y a b c u x y) = f x * g y := by
  simp [contract, atDegree, h]

theorem contract_off {X Y : GradedVec k I} {a b b' c : I} {u : M} (h : b' ≠ b)
    (f : Fiber X a →ₗ[k] k) (g : Fiber Y b →ₗ[k] k) (x : Fiber X a) (y : Fiber Y b') :
    N.contract a b c f g (N.pure X Y a b' c u x y) = 0 := by
  by_cases hv : N.allows a b' c u <;> simp [contract, atDegree, h, hv]

end Contract

/-- The right path through `y` applied to the three canonical generators. -/
def rightVector (a b c d y : I) : Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d :=
  N.pure _ _ a y d () (lineOne a) (N.pure _ _ b c y () (lineOne b) (lineOne c))

/-- The linear functional dual to the right path through `y`. -/
def rightCoord (a b c d y : I) : Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d →ₗ[k] k :=
  N.contract a y d (lineCoord a) (N.contract b c y (lineCoord b) (lineCoord c))

theorem rightCoord_vector {a b c d y : I} (hb : N.allows b c y ()) (ha : N.allows a y d ())
    (z : I) : N.rightCoord a b c d y (N.rightVector (k := k) a b c d z) =
      if z = y then 1 else 0 := by
  by_cases h : z = y
  · subst z
    simp [rightCoord, rightVector, N.contract_pure ha, N.contract_pure hb]
  · simp [rightCoord, rightVector, N.contract_off h, h]

/-- A linear map out of a tensor product of two homogeneous lines is determined
by its value on the pure generator. -/
theorem lineTensor_ext {a b c : I} {E : Type*} [AddCommGroup E] [Module k E]
    {f g : Fiber (N.tensor (L a) (L b)) c →ₗ[k] E}
    (h : N.allows a b c () →
      f (N.pure _ _ a b c () (lineOne a) (lineOne b)) =
      g (N.pure _ _ a b c () (lineOne a) (lineOne b))) : f = g := by
  apply N.tensor_ext
  intro i j _ hij x y
  by_cases hi : a = i
  · subst i
    by_cases hj : b = j
    · subst j
      rw [← lineCoord_smul a x, ← lineCoord_smul b y]
      simp only [map_smul, LinearMap.smul_apply, h hij]
    · let : Subsingleton (Fiber (L b) j) := GradedVec.line_off k hj
      simp [Subsingleton.elim y 0]
  · let : Subsingleton (Fiber (L a) i) := GradedVec.line_off k hi
    simp [Subsingleton.elim x 0]

theorem rightVector_ext (a b c d : I) {E : Type*} [AddCommGroup E] [Module k E]
    {f g : Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d →ₗ[k] E}
    (h : ∀ y, N.allows b c y () → N.allows a y d () →
      f (N.rightVector a b c d y) = g (N.rightVector a b c d y)) : f = g := by
  apply N.tensor_ext
  intro i y _ hi x v
  by_cases ha : a = i
  · subst i
    let l := N.pure (L a) (N.tensor (L b) (L c)) a y d () x
    have eq : f.comp l = g.comp l := by
      apply N.lineTensor_ext
      intro hy
      dsimp only [LinearMap.comp_apply, l]
      rw [← lineCoord_smul a x]
      simp only [map_smul, LinearMap.smul_apply]
      exact congrArg (lineCoord a x • ·) (h y hy hi)
    exact DFunLike.congr_fun eq v
  · let : Subsingleton (Fiber (L a) i) := GradedVec.line_off k ha
    simp [Subsingleton.elim x 0]

/-- Resolution of the identity `v = ∑ y, coord y v • path y`. -/
theorem right_expansion (a b c d : I)
    (v : Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d) :
    v = ∑ y, N.rightCoord a b c d y v • N.rightVector a b c d y := by
  have eq : LinearMap.id = ∑ y, (N.rightCoord (k := k) a b c d y).smulRight
      (N.rightVector a b c d y) := by
    apply N.rightVector_ext
    intro y hy ha
    simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
    rw [Finset.sum_eq_single y]
    · simp [N.rightCoord_vector hy ha]
    · intro z _ hz
      simp [rightCoord, rightVector, N.contract_off (Ne.symm hz)]
    · simp
  simpa only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply] using
    DFunLike.congr_fun eq v

end CatLib.FusionMultiplicity.Rules
