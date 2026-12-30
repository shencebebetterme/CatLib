/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:13:26 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.GroupTheory.AssociatorNormalization

/-! # Pointed fusion rules over a commutative ring

A product of homogeneous lines has just one channel, although the
ambient set of multiplicity indices can be arbitrary. Extracting the
single entry of each associator recovers a cocycle in the units of
the coefficient ring, compatibly with every specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
variable {I M G R : Type} [DecidableEq I] [DecidableEq M] [Group G]

structure PointedSlots (N : Rules I M) (G : Type) [Group G] where
  label : G ≃ I
  slot : G → G → M
  sole (a b : G) (t : I) (i : M) :
    N.allows (label a) (label b) t i ↔ t = label (a*b) ∧ i = slot a b

namespace PointedSlots
variable {N : Rules I M} (s : PointedSlots N G)

def left (a b c : G) : Path I M := (s.label (a*b), s.slot a b, s.slot (a*b) c)

def right (a b c : G) : Path I M := (s.label (b*c), s.slot b c, s.slot a (b*c))

theorem left_valid (a b c : G) :
    N.leftValid (s.label a) (s.label b) (s.label c) (s.label (a*b*c)) (s.left a b c) := by
  simp [leftValid, left, s.sole]

theorem left_unique (a b c : G) {d : I} {p : Path I M}
    (h : N.leftValid (s.label a) (s.label b) (s.label c) d p) :
    d = s.label (a*b*c) ∧ p = s.left a b c := by
  rcases p with ⟨p,i,j⟩
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨rfl,rfl⟩ := (s.sole a b p i).mp h₁
  obtain ⟨rfl,rfl⟩ := (s.sole (a*b) c d j).mp h₂
  exact ⟨rfl,rfl⟩

theorem right_unique (a b c : G) {d : I} {q : Path I M}
    (h : N.rightValid (s.label a) (s.label b) (s.label c) d q) :
    q = s.right a b c := by
  rcases q with ⟨q,i,j⟩
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨rfl,rfl⟩ := (s.sole b c q i).mp h₁
  exact Prod.ext rfl (Prod.ext rfl ((s.sole a (b*c) d j).mp h₂).2)

@[simp] theorem label_one : s.label 1 = N.unit := by
  have h := (s.sole (s.label.symm N.unit) 1 (s.label 1) N.unitSlot).mp
    (by simp [N.unit_left])
  simpa using h.1

@[simp] theorem slot_one_mul (a : G) : s.slot 1 a = N.unitSlot :=
  ((s.sole 1 a (s.label a) N.unitSlot).mp (by simp [N.unit_left])).2.symm

@[simp] theorem slot_mul_one (a : G) : s.slot a 1 = N.unitSlot :=
  ((s.sole a 1 (s.label a) N.unitSlot).mp (by simp [N.unit_right])).2.symm

variable [Fintype I] [Fintype M] [CommRing R] (A : N.Recoupling R)

def coeff (a b c : G) : R :=
  A.F (s.label a) (s.label b) (s.label c) (s.label (a*b*c)) (s.left a b c) (s.right a b c)

theorem coeff_mul_inverse (a b c : G) :
    s.coeff A a b c *
      A.G (s.label a) (s.label b) (s.label c) (s.label (a*b*c)) (s.left a b c) (s.right a b c) =
    1 := by
  have h := A.rows (s.label a) (s.label b) (s.label c) (s.label (a*b*c))
    (s.left a b c) (s.left a b c)
  rw [ite_eq_left ⟨rfl,s.left_valid a b c⟩, Finset.sum_eq_single (s.right a b c)] at h
  · exact h
  · intro q _ hq
    apply mul_eq_zero_of_left
    by_contra hn
    exact hq (s.right_unique a b c (A.supportF _ _ _ _ _ _ hn).2)
  · simp

theorem invertible (a b c : G) : IsUnit (s.coeff A a b c) :=
  let h := s.coeff_mul_inverse A a b c
  ⟨⟨_, _, h, (mul_comm _ _).trans h⟩,rfl⟩

def associator (a b c : G) : Rˣ := (s.invertible A a b c).unit

@[simp] theorem associator_val (a b c : G) : (s.associator A a b c : R) = s.coeff A a b c := rfl

theorem cocycle : IsAssociatorCocycle (s.associator A) := by
  intro a b c d
  apply Units.ext
  simp only [Units.val_mul, associator_val]
  have h := A.pentagon (s.label a) (s.label b) (s.label c) (s.label d)
    (s.label (a*b*c*d)) (s.label (a*b)) (s.label (a*b*c)) (s.label (c*d)) (s.label (b*c*d))
    (s.slot a b) (s.slot (a*b) c) (s.slot (a*b*c) d) (s.slot c d) (s.slot b (c*d)) (s.slot a (b*c*d))
  rw [Finset.sum_eq_single (s.right a b c)] at h
  · rw [Finset.sum_eq_single (s.slot (b*c) d)] at h
    · rw [Finset.sum_eq_single (s.slot (a*b) (c*d))] at h
      · simpa only [coeff,left,right,mul_assoc] using h.symm
      · intro g _ hg
        apply mul_eq_zero_of_left
        by_contra hn
        exact hg (congrArg (fun q => q.2.2) (s.right_unique (a*b) c d (A.supportF _ _ _ _ _ _ hn).2))
      · simp
    · intro v _ hv
      apply mul_eq_zero_of_left
      apply mul_eq_zero_of_right
      by_contra hn
      exact hv (congrArg (fun q => q.2.1) (s.right_unique a (b*c) d (A.supportF _ _ _ _ _ _ hn).2))
    · simp
  · intro q _ hq
    refine Finset.sum_eq_zero fun v _ => ?_
    apply mul_eq_zero_of_left
    apply mul_eq_zero_of_left
    by_contra hn
    exact hq (s.right_unique a b c (A.supportF _ _ _ _ _ _ hn).2)
  · simp

/-- In the unique channels through the tensor unit the recoupling
triangle gives the normalized group cocycle. -/
theorem normalized : IsNormalizedAssociator (s.associator A) := by
  apply (s.cocycle A).normalized_of_middle
  intro a b
  apply Units.ext
  have h := A.triangle (s.label a) (s.label b) (s.label (a*b)) (s.slot a b)
    ((s.sole a b _ _).mpr ⟨rfl,rfl⟩) (s.right a 1 b)
  simpa [coeff,left,right] using h

theorem associator_map {S : Type} [CommRing S] (f : R →+* S) (a b c : G) :
    s.associator (A.map f) a b c = Units.map f.toMonoidHom (s.associator A a b c) :=
  Units.ext rfl

end PointedSlots
end CatLib.FusionMultiplicity.Rules
