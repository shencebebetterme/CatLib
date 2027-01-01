/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:33:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RatioPoints
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # A single Kummer character on a two-scale direction
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k K E U : Type} [Field k] [Field K] [Algebra k K] [Fintype E] [Field U]
    {a y : E → Kˣ} {L : IntermediateField k K} {n m : ℕ}
    {f : ∀ i, Flag k (values a) i n} {i : Choice E} {Z : Set E} {c : E → k}
variable {F : IntermediateField k K} [IsAlgClosed k] {g h : Gal(K/F)}

theorem scalar_of_pow_one {z : K} (pos : 0 < m) (e : z ^ m = 1) :
    ∃ b : k, algebraMap k K b = z := by
  have hu : IsIntegral k z := IsIntegral.of_pow pos (by rw [e]; exact isIntegral_one)
  obtain ⟨c,q⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k K)).2 ⟨z,hu⟩
  exact ⟨c,congrArg Subtype.val q⟩

omit [IsAlgClosed k] in
theorem ratio_torsion (u : Kˣ) (b : u.val ^ m ∈ F) (g : Gal(K/F)) :
    (g u.val / u.val) ^ m = 1 := by
  rw [div_pow,← map_pow,show g (u.val^m) = u.val^m from fixes b g,
    div_self (pow_ne_zero _ u.ne_zero)]

def rootChar (u : Kˣ) (pos : 0 < m) (b : u.val ^ m ∈ F) : Gal(K/F) →* K where
  toFun g := g u.val / u.val
  map_one' := div_self u.ne_zero
  map_mul' g h := by
    obtain ⟨c,e⟩ := scalar_of_pow_one (k := k) pos (ratio_torsion u b h)
    have f : g (h u.val / u.val) = h u.val / u.val :=
      fixes (e ▸ F.algebraMap_mem c) g
    rw [AlgEquiv.mul_apply,mul_comm,← f,map_div₀,div_mul_div_cancel₀ ((map_ne_zero g).mpr u.ne_zero)]

theorem rootChar_one (u : Kˣ) (pos : 0 < m) (b : u.val ^ m ∈ F) (g : Gal(K/F)) :
    rootChar u pos b g = 1 ↔ g u.val = u.val := div_eq_one_iff_eq u.ne_zero

theorem rootChar_conj (u : Kˣ) (pos : 0 < m) (b : u.val ^ m ∈ F) (g h : Gal(K/F)) :
    rootChar u pos b (h*g*h⁻¹) = rootChar u pos b g := by
  rw [map_mul,map_mul,mul_comm _ (rootChar _ _ _ g),mul_assoc,← map_mul,mul_inv_cancel,
    map_one,mul_one]

namespace Layer
variable (A : Layer m a y L f)

include A in
omit [IsAlgClosed k] in
theorem root_mem (d : E) : (y d).val ^ m ∈ fieldOf k a := by
  rw [← Units.val_pow_eq_pow_val,A.root]
  exact IntermediateField.subset_adjoin _ _ (mem_range_self (f := values a) d)

def phase (d : E) : Gal(K/(fieldOf k a)) →* K := rootChar (y d) A.pos (A.root_mem d)

variable (d b : E) (t : Gal(K/(fieldOf k a)))

theorem phase_eq : A.phase d t = t (y d).val / (y d).val := rfl

theorem phase_pow : A.phase d t ^ m = 1 := ratio_torsion _ (A.root_mem d) t

theorem phase_conj (v : Gal(K/(fieldOf k a))) :
    A.phase d (v*t*v⁻¹) = A.phase d t := rootChar_conj _ _ _ _ _

theorem phase_same :
    A.phase d t = A.phase b t ↔ t (y d / y b).val = (y d / y b).val := by
  rw [phase_eq,phase_eq,Units.val_div_eq_div_val,map_div₀,div_eq_div_iff (y d).ne_zero (y b).ne_zero,
    div_eq_div_iff ((map_ne_zero t).mpr (y b).ne_zero) (y b).ne_zero,mul_comm (y d).val]

end Layer

end CatLib.Frobenius.External.Companion.Specialization.Arrangement
