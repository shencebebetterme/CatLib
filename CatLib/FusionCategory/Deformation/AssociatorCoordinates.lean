/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:47:24 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator
public import CatLib.FusionCategory.FusionMultiplicity.PathCoordinates

/-! # Dual fusion-tree coordinates for arbitrary multiplicities

The left and right trees carry two independent multiplicity indices.
The families below are indexed by all paths `p : I × M × M`. Inadmissible
paths contribute zero to both the vectors and their dual coordinates.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels

variable {I : Type z} {M : Type} {k : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    (N : Rules I M)
local notation "L" => GradedVec.line k

/-- Contract a single trivalent vertex with fixed slot `i` and fixed
linear functionals on the two incoming graded pieces. -/
def slotCoord {X Y : GradedVec k I} (a b c : I) (i : M)
    (f : Fiber X a →ₗ[k] k) (g : Fiber Y b →ₗ[k] k) : Fiber (N.tensor X Y) c →ₗ[k] k :=
  N.desc X Y c fun p q j => if j = i then (atDegree f p).smulRight (atDegree g q) else 0

theorem slotCoord_pure {X Y : GradedVec k I} (a b c : I) (i j : M)
    (f : Fiber X a →ₗ[k] k) (g : Fiber Y b →ₗ[k] k) (x : Fiber X a) (y : Fiber Y b) :
    N.slotCoord a b c i f g (N.pure X Y a b c j x y) =
      if j = i ∧ N.allows a b c i then f x * g y else 0 := by
  by_cases h : j = i
  · subst j
    simp [slotCoord,atDegree]
  · simp [slotCoord,h]

theorem slotCoord_left_off {X Y : GradedVec k I} {a a' : I} (h : a' ≠ a)
    (b c : I) (i j : M) (f : Fiber X a →ₗ[k] k) (g : Fiber Y b →ₗ[k] k)
    (x : Fiber X a') (y : Fiber Y b) :
    N.slotCoord a b c i f g (N.pure X Y a' b c j x y) = 0 := by
  by_cases e : j = i <;> simp [slotCoord,atDegree,e,h]

theorem slotCoord_right_off {X Y : GradedVec k I} {b b' : I} (h : b' ≠ b)
    (a c : I) (i j : M) (f : Fiber X a →ₗ[k] k) (g : Fiber Y b →ₗ[k] k)
    (x : Fiber X a) (y : Fiber Y b') :
    N.slotCoord a b c i f g (N.pure X Y a b' c j x y) = 0 := by
  by_cases e : j = i <;> simp [slotCoord,atDegree,e,h]

/-- The left-associated tree with channel `p.1` and copy indices `p.2`. -/
def leftPath (a b c d : I) (p : Path I M) : Fiber (N.tensor (N.tensor (L a) (L b)) (L c)) d :=
  N.pure _ _ p.1 c d p.2.2 (N.pure _ _ a b p.1 p.2.1 (lineOne a) (lineOne b)) (lineOne c)

/-- The right-associated tree with channel `p.1` and copy indices `p.2`. -/
def rightPath (a b c d : I) (p : Path I M) : Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d :=
  N.pure _ _ a p.1 d p.2.2 (lineOne a) (N.pure _ _ b c p.1 p.2.1 (lineOne b) (lineOne c))

/-- Extract a left path's coefficient by contracting its two vertices. -/
def readLeft (a b c d : I) (p : Path I M) :
    Fiber (N.tensor (N.tensor (L a) (L b)) (L c)) d →ₗ[k] k :=
  N.slotCoord p.1 c d p.2.2 (N.slotCoord a b p.1 p.2.1 (lineCoord a) (lineCoord b)) (lineCoord c)

/-- Extract a right path's coefficient by contracting its two vertices. -/
def readRight (a b c d : I) (p : Path I M) :
    Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d →ₗ[k] k :=
  N.slotCoord a p.1 d p.2.2 (lineCoord a) (N.slotCoord b c p.1 p.2.1 (lineCoord b) (lineCoord c))

@[simp] theorem readLeft_path (a b c d : I) (p q : Path I M) :
    N.readLeft a b c d p (N.leftPath (k := k) a b c d q) =
      if q = p ∧ N.leftValid a b c d q then 1 else 0 := by
  obtain ⟨x,i,j⟩ := p
  obtain ⟨y,l,m⟩ := q
  by_cases h : y = x
  · subst y
    by_cases hi : l = i <;> by_cases hj : m = j <;>
      simp [readLeft,leftPath,slotCoord_pure,leftValid,hi,hj,ite_and]
    split_ifs <;> rfl
  · simp [readLeft,leftPath,N.slotCoord_left_off h,h]

@[simp] theorem readRight_path (a b c d : I) (p q : Path I M) :
    N.readRight a b c d p (N.rightPath (k := k) a b c d q) =
      if q = p ∧ N.rightValid a b c d q then 1 else 0 := by
  obtain ⟨x,i,j⟩ := p
  obtain ⟨y,l,m⟩ := q
  by_cases h : y = x
  · subst y
    by_cases hi : l = i <;> by_cases hj : m = j <;>
      simp [readRight,rightPath,slotCoord_pure,rightValid,hi,hj,ite_and]
    split_ifs <;> rfl
  · simp [readRight,rightPath,N.slotCoord_right_off h,h]


/-- The pure vectors for all copies of `a ⊗ b → c` span the fiber. -/
theorem pair_ext {a b c : I} {E : Type*} [AddCommGroup E] [Module k E]
    {f g : Fiber (N.tensor (L a) (L b)) c →ₗ[k] E}
    (h : ∀ i, N.allows a b c i →
      f (N.pure _ _ a b c i (lineOne a) (lineOne b)) =
      g (N.pure _ _ a b c i (lineOne a) (lineOne b))) : f = g := by
  apply N.tensor_ext
  intro p q i hi x y
  by_cases hp : a = p
  · subst p
    by_cases hq : b = q
    · subst q
      rw [← lineCoord_smul a x,← lineCoord_smul b y]
      simp only [map_smul,LinearMap.smul_apply,h i hi]
    · let : Subsingleton (Fiber (L b) q) := GradedVec.line_off k hq
      simp [Subsingleton.elim y 0]
  · let : Subsingleton (Fiber (L a) p) := GradedVec.line_off k hp
    simp [Subsingleton.elim x 0]

theorem leftPath_ext (a b c d : I) {E : Type*} [AddCommGroup E] [Module k E]
    {f g : Fiber (N.tensor (N.tensor (L a) (L b)) (L c)) d →ₗ[k] E}
    (h : ∀ p, N.leftValid a b c d p → f (N.leftPath a b c d p) = g (N.leftPath a b c d p)) :
    f = g := by
  apply N.tensor_ext
  intro x r j hj v z
  by_cases hc : c = r
  · subst r
    let l := (N.pure (N.tensor (L a) (L b)) (L c) x c d j).flip z
    have eq : f.comp l = g.comp l := by
      apply N.pair_ext
      intro i hi
      dsimp only [LinearMap.comp_apply,l,LinearMap.flip_apply]
      rw [← lineCoord_smul c z]
      simp only [map_smul]
      exact congrArg (lineCoord c z • ·) (h (x,i,j) (by simp [leftValid,hi,hj]))
    exact DFunLike.congr_fun eq v
  · let : Subsingleton (Fiber (L c) r) := GradedVec.line_off k hc
    simp [Subsingleton.elim z 0]

theorem rightPath_ext (a b c d : I) {E : Type*} [AddCommGroup E] [Module k E]
    {f g : Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d →ₗ[k] E}
    (h : ∀ p, N.rightValid a b c d p → f (N.rightPath a b c d p) = g (N.rightPath a b c d p)) :
    f = g := by
  apply N.tensor_ext
  intro r y j hj x v
  by_cases ha : a = r
  · subst r
    let l := N.pure (L a) (N.tensor (L b) (L c)) a y d j x
    have eq : f.comp l = g.comp l := by
      apply N.pair_ext
      intro i hi
      dsimp only [LinearMap.comp_apply,l]
      rw [← lineCoord_smul a x]
      simp only [map_smul,LinearMap.smul_apply]
      exact congrArg (lineCoord a x • ·) (h (y,i,j) (by simp [rightValid,hi,hj]))
    exact DFunLike.congr_fun eq v
  · let : Subsingleton (Fiber (L a) r) := GradedVec.line_off k ha
    simp [Subsingleton.elim x 0]

/-- Resolution of the identity in the left bracketing. -/
theorem expandLeft (a b c d : I) (v : Fiber (N.tensor (N.tensor (L a) (L b)) (L c)) d) :
    v = ∑ p, N.readLeft a b c d p v • N.leftPath a b c d p := by
  have eq : LinearMap.id = ∑ p, (N.readLeft (k := k) a b c d p).smulRight
      (N.leftPath a b c d p) := by
    apply N.leftPath_ext
    intro p hp
    simp [LinearMap.sum_apply,hp,ite_smul]
  simpa only [LinearMap.id_apply,LinearMap.sum_apply,LinearMap.smulRight_apply] using
    DFunLike.congr_fun eq v

/-- Resolution of the identity in the right bracketing. -/
theorem expandRight (a b c d : I) (v : Fiber (N.tensor (L a) (N.tensor (L b) (L c))) d) :
    v = ∑ p, N.readRight a b c d p v • N.rightPath a b c d p := by
  have eq : LinearMap.id = ∑ p, (N.readRight (k := k) a b c d p).smulRight
      (N.rightPath a b c d p) := by
    apply N.rightPath_ext
    intro p hp
    simp [LinearMap.sum_apply,hp,ite_smul]
  simpa only [LinearMap.id_apply,LinearMap.sum_apply,LinearMap.smulRight_apply] using
    DFunLike.congr_fun eq v


theorem leftPath_zero {a b c d : I} {p : Path I M} (h : ¬N.leftValid a b c d p) :
    N.leftPath (k := k) a b c d p = 0 := by
  simp only [leftValid,Bool.and_eq_true] at h
  rcases not_and_or.mp h with h | h <;> simp [leftPath,pure,h]

theorem rightPath_zero {a b c d : I} {p : Path I M} (h : ¬N.rightValid a b c d p) :
    N.rightPath (k := k) a b c d p = 0 := by
  simp only [rightValid,Bool.and_eq_true] at h
  rcases not_and_or.mp h with h | h <;> simp [rightPath,pure,h]

theorem readLeft_zero {a b c d : I} {p : Path I M} (h : ¬N.leftValid a b c d p) :
    N.readLeft (k := k) a b c d p = 0 := by
  apply N.leftPath_ext
  intro q hq
  have e : q ≠ p := by rintro rfl; contradiction
  simp [e]

theorem readRight_zero {a b c d : I} {p : Path I M} (h : ¬N.rightValid a b c d p) :
    N.readRight (k := k) a b c d p = 0 := by
  apply N.rightPath_ext
  intro q hq
  have e : q ≠ p := by rintro rfl; contradiction
  simp [e]

end CatLib.FusionMultiplicity.Rules
