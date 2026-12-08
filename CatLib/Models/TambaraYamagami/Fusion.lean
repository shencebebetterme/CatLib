/-
Adapted from PaperLib.CategoryTheory.Monoidal.TambaraYamagami (e40841e3).
Released under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Simple labels and fusion multiplicities for Tambara–Yamagami rules -/

@[expose] public section

namespace CatLib.TambaraYamagami

/-- Index type for the simple objects of a Tambara–Yamagami fusion category attached to `A`:
an invertible object `grp a` for each `a : A` together with a distinguished self-dual object
`duality`. -/
inductive Label (A : Type*)
  /-- Invertible simple object graded by `a : A`. -/
  | grp (a : A)
  /-- Distinguished self-dual label whose square sums the group labels. -/
  | duality
  deriving DecidableEq

section ObjInstances

variable {A : Type*}

/-- Pointed `Inhabited` instance on `Label A` selecting the unit grade `grp 0`. -/
instance instInhabitedLabel [Zero A] : Inhabited (Label A) := ⟨.grp 0⟩

/-- `Label A` has at least two distinct elements whenever `A` is nonempty. -/
instance instNontrivialLabel [Nonempty A] : Nontrivial (Label A) :=
  let ⟨a⟩ := ‹Nonempty A›
  ⟨⟨.grp a, .duality, by simp⟩⟩

/-- Canonical equivalence identifying `Label A` with `Option A`. -/
def labelEquivOption (A : Type*) : Label A ≃ Option A where
  toFun | .grp a => some a | .duality => none
  invFun | some a => .grp a | none => .duality
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp, grind =] theorem labelEquivOption_grp (a : A) :
    labelEquivOption A (.grp a) = some a := rfl

@[simp, grind =] theorem labelEquivOption_duality :
    labelEquivOption A .duality = none := rfl

@[simp, grind =] theorem labelEquivOption_symm_some (a : A) :
    (labelEquivOption A).symm (some a) = .grp a := rfl

@[simp, grind =] theorem labelEquivOption_symm_none :
    (labelEquivOption A).symm none = .duality := rfl

/-- Finite-type instance on `Label A` transported from `Option A`. -/
instance instFintypeLabel [Fintype A] : Fintype (Label A) :=
  Fintype.ofEquiv (Option A) (labelEquivOption A).symm

/-- A Tambara–Yamagami category over `A` has `|A| + 1` simple objects. -/
@[simp] theorem card_label [Fintype A] :
    Fintype.card (Label A) = Fintype.card A + 1 := by
  rw [Fintype.card_congr (labelEquivOption A), Fintype.card_option]

/-- Decomposes a finite sum over `Label A` into the group sector plus `duality`. -/
theorem sum_label {M : Type*} [Fintype A] [AddCommMonoid M]
    (f : Label A → M) :
    ∑ x : Label A, f x = (∑ a : A, f (.grp a)) + f .duality := by
  rw [← (labelEquivOption A).symm.sum_comp, Fintype.sum_option, add_comm]
  rfl

/-- A sum supported on the duality label. -/
lemma sum_eq_duality {A k : Type*} [Fintype A] [AddCommMonoid k]
    (f : Label A → k) (hf : ∀ m : A, f (.grp m) = 0) :
    ∑ u : Label A, f u = f .duality := by
  rw [sum_label, Finset.sum_eq_zero fun m _ ↦ hf m, zero_add]

/-- A sum supported on a single group label. -/
lemma sum_eq_grp {A k : Type*} [Fintype A] [AddCommMonoid k] (m₀ : A)
    (f : Label A → k) (hd : f .duality = 0) (hm : ∀ m, m ≠ m₀ → f (.grp m) = 0) :
    ∑ u : Label A, f u = f (.grp m₀) := by
  rw [sum_label, hd, add_zero, Finset.sum_eq_single m₀ (fun m _ h ↦ hm m h) (by simp)]

end ObjInstances

section FusionMultiplicity

/-- Fusion multiplicity `N_{x, y}^z` of the Tambara–Yamagami fusion rules over `A`. -/
def fusion {A : Type*} [AddGroup A] [DecidableEq A]
    (x y z : Label A) : ℕ :=
  match x, y, z with
  | .grp a, .grp b, .grp c => if a + b = c then 1 else 0
  | .grp _, .duality, .duality => 1
  | .duality, .grp _, .duality => 1
  | .duality, .duality, .grp _ => 1
  | _, _, _ => 0

section AddGroupFusion

variable {A : Type*} [AddGroup A] [DecidableEq A]

@[simp, grind =] theorem fusion_grp_grp_grp (a b c : A) :
    fusion (.grp a) (.grp b) (.grp c) = if a + b = c then 1 else 0 := rfl

@[simp, grind =] theorem fusion_grp_grp_duality (a b : A) :
    fusion (.grp a) (.grp b) .duality = 0 := rfl

@[simp, grind =] theorem fusion_grp_duality_grp (a c : A) :
    fusion (.grp a) .duality (.grp c) = 0 := rfl

@[simp, grind =] theorem fusion_grp_duality_duality (a : A) :
    fusion (.grp a) .duality .duality = 1 := rfl

@[simp, grind =] theorem fusion_duality_grp_grp (b c : A) :
    fusion .duality (.grp b) (.grp c) = 0 := rfl

@[simp, grind =] theorem fusion_duality_grp_duality (b : A) :
    fusion .duality (.grp b) .duality = 1 := rfl

@[simp, grind =] theorem fusion_duality_duality_grp (c : A) :
    fusion .duality .duality (.grp c) = 1 := rfl

@[simp, grind =] theorem fusion_duality_duality_duality :
    fusion (.duality : Label A) .duality .duality = 0 := rfl

/-- Left unit law for `fusion`: fusing with `grp 0` on the left is Kronecker's
delta. -/
@[simp] theorem fusion_grp_zero_left (y z : Label A) :
    fusion (.grp 0) y z = if y = z then 1 else 0 := by
  cases y <;> cases z <;> simp

/-- Right unit law for `fusion`: fusing with `grp 0` on the right is Kronecker's
delta. -/
@[simp] theorem fusion_grp_zero_right (x z : Label A) :
    fusion x (.grp 0) z = if x = z then 1 else 0 := by
  cases x <;> cases z <;> simp

/-- Associativity of the Tambara–Yamagami fusion multiplicities over any finite group `A`. -/
theorem fusion_assoc [Fintype A] (x y z w : Label A) :
    ∑ p : Label A, fusion x y p * fusion p z w =
      ∑ q : Label A, fusion x q w * fusion y z q := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp only [sum_label,
    fusion_grp_grp_grp, fusion_grp_grp_duality,
    fusion_grp_duality_grp, fusion_grp_duality_duality,
    fusion_duality_grp_grp, fusion_duality_grp_duality,
    fusion_duality_duality_grp, fusion_duality_duality_duality,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rename_i a b c d
    rw [Finset.sum_eq_single (a + b), Finset.sum_eq_single (b + c)]
    · simp [add_assoc]
    · intro q _ hq; simp [hq.symm]
    · simp
    · intro p _ hp; simp [hp.symm]
    · simp
  · rename_i a d
    rw [Finset.sum_eq_single (-a + d)]
    · simp
    · intro q _ hq
      have hne : a + q ≠ d := fun h ↦ hq (eq_neg_add_of_add_eq h)
      simp [hne]
    · simp
  · rename_i c d
    rw [Finset.sum_eq_single (d - c)]
    · simp
    · intro p _ hp
      have hne : p + c ≠ d := fun h ↦ hp (eq_sub_of_add_eq h)
      simp [hne]
    · simp

end AddGroupFusion

/-- Commutativity of `fusion` when `A` is an additive commutative group. -/
theorem fusion_comm {A : Type*} [AddCommGroup A] [DecidableEq A]
    (x y z : Label A) :
    fusion x y z = fusion y x z := by
  cases x <;> cases y <;> cases z <;> simp [add_comm]

end FusionMultiplicity

end CatLib.TambaraYamagami
