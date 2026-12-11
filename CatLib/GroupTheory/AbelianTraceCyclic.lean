module

public import CatLib.GroupTheory.QuadraticBicharacter
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Ring

/-! # A cocycle for each quadratic form on a cyclic group

Choose a generator g and lift its powers to integers l(x). Writing
d(x,y) = l(x)+l(y)−l(xy), the braiding exponent is l(x)l(y) and the
associator exponent is l(x)d(y,z), both with base q(g). The carries are
multiples of the order of g, which kills the pentagon error and twice
the error in the second hexagon.
-/

@[expose] public section
namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

theorem quadratic_one (q : quadraticForms G A) : q.val 1 = 1 := by
  have e : polar q.val 1 1 = 1 := (bilinear q 1).map_one
  simpa [polar] using e

theorem quadratic_mul (q : quadraticForms G A) (x y : G) :
    q.val (x*y) = bilinear q x y * (q.val x * q.val y) :=
  (div_mul_cancel (q.val (x*y)) (q.val x * q.val y)).symm

theorem quadratic_pow (q : quadraticForms G A) (x : G) (n : ℕ) :
    q.val (x^n) = (q.val x)^(n*n) := by
  induction n with
  | zero => simp [quadratic_one]
  | succ n ih =>
    rw [pow_succ, quadratic_mul, ih, map_pow, MonoidHom.pow_apply, bilinear_self]
    rw [← pow_two, ← pow_mul, ← pow_succ, ← pow_add]
    congr 1
    ring

theorem quadratic_zpow (q : quadraticForms G A) (x : G) (n : ℤ) :
    q.val (x^n) = (q.val x)^(n*n) := by
  cases n with
  | ofNat n =>
    change q.val (x ^ (↑n : ℤ)) = q.val x ^ ((↑n : ℤ) * ↑n)
    rw [← Nat.cast_mul, zpow_natCast, zpow_natCast, quadratic_pow]
  | negSucc n =>
    rw [zpow_negSucc, q.property.1, quadratic_pow]
    change _ = _ ^ (-(↑(n+1) : ℤ) * -(↑(n+1) : ℤ))
    rw [neg_mul_neg, ← Nat.cast_mul, zpow_natCast]

private theorem zpow_eq_of_sub {a : A} {n m : ℤ} (h : a^(n-m) = 1) : a^n = a^m := by
  rwa [zpow_sub, mul_inv_eq_one] at h

/-- Trace is surjective for every cyclic grading group, including even order. -/
theorem exists_cocycle_of_cyclic [IsCyclic G] (q : quadraticForms G A) :
    ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val x := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  choose l hl using (fun x => Subgroup.mem_zpowers_iff.mp (hg x))
  let N : ℤ := orderOf g
  let p := q.val g
  let d x y := l x + l y - l (x*y)
  have eqN : g^N = 1 := by simp [N, pow_orderOf_eq_one]
  have sq : p^(N*N) = 1 := by rw [← quadratic_zpow, eqN, quadratic_one]
  have twice : p^(2*N) = 1 := by
    rw [zpow_mul, zpow_ofNat, pow_two, ← bilinear_self, ← map_zpow, eqN, map_one]
  have dvd (x y : G) : N ∣ d x y := by
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simp [d, zpow_sub, zpow_add, hl]
  let w x y z := p^(l x * d y z)
  let c x y := p^(l x * l y)
  refine ⟨⟨(w,c), ⟨?_, ?_, ?_⟩⟩, fun x => ?_⟩
  · intro x y z t
    change w (x*y) z t * w x y (z*t) = w x y z * w x (y*z) t * w y z t
    simp only [w, ← zpow_add]
    apply zpow_eq_of_sub
    have e : (l (x*y) * d z t + l x * d y (z*t)) -
        (l x * d y z + l x * d (y*z) t + l y * d z t) = -(d x y * d z t) := by
      simp only [d, mul_assoc]; ring
    obtain ⟨a, ha⟩ := dvd x y
    obtain ⟨b, hb⟩ := dvd z t
    rw [e, ha, hb, show -(N*a*(N*b)) = (N*N)*-(a*b) by ring, zpow_mul, sq, one_zpow]
  · intro x y z
    change w y z x * c x (y*z) * w x y z = c x z * w y x z * c x y
    simp only [w, c, d, mul_comm z x, ← zpow_add]
    congr 1
    ring
  · intro x y z
    change (w z x y)⁻¹ * c (x*y) z * (w x y z)⁻¹ = c x z * (w x z y)⁻¹ * c y z
    simp only [w, c, ← zpow_neg, ← zpow_add]
    apply zpow_eq_of_sub
    have e : (-(l z*d x y) + l (x*y)*l z + -(l x*d y z)) -
        (l x*l z + -(l x*d z y) + l y*l z) = -2*l z*d x y := by
      simp only [d, mul_comm z y]; ring
    obtain ⟨a, ha⟩ := dvd x y
    rw [e, ha, show -2*l z*(N*a) = (2*N)*-(l z*a) by ring, zpow_mul, twice, one_zpow]
  · exact ((quadratic_zpow q g (l x)).symm.trans (congrArg q.val (hl x)))

end CatLib.AbelianThreeCocycle
