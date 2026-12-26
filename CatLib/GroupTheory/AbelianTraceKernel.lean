/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:57:51 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceGeneral
public import CatLib.GroupTheory.AbelianTraceCyclicKernel
public import CatLib.GroupTheory.AbelianTraceSurjective
public import CatLib.CategoryTheory.Monoidal.SkeletalBraiding

/-! # Injectivity of the Eilenberg–Mac Lane trace for finite abelian groups

The tensor functor of the braided skeletal category compares the associator
on a product with the two associators on its factors. This reduces the
ordinary associator to cyclic subgroups. After trivializing it, one is
left with an alternating bicharacter. Ordering the cyclic factors gives
a two-cochain with exactly this commutator.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- Induction on the identity endomorphism using a cyclic factorization. -/
theorem cyclicFactors [Finite G] (P : (G →* G) → Prop) (one : P 1)
    (join : ∀ f g, P f → P g → P (f*g))
    (axis : ∀ (V : Type) [CommGroup V] [Finite V] [IsCyclic V] (i : V →* G) (p : G →* V),
      P (i.comp p)) : P (MonoidHom.id G) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let V i := Multiplicative (ZMod (n i))
  let inc (i : ι) : V i →* G := e.symm.toMonoidHom.comp (MonoidHom.mulSingle V i)
  let pr (i : ι) : G →* V i := (Pi.evalMonoidHom V i).comp e.toMonoidHom
  let F i := (inc i).comp (pr i)
  have combined (s : Finset ι) : P (∏ i ∈ s, F i) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert i s hi ih =>
      have : NeZero (n i) := ⟨by have := hn i; omega⟩
      rw [Finset.prod_insert hi]
      exact join _ _ (axis (V i) (inc i) (pr i)) ih
  convert combined Finset.univ using 1
  apply MonoidHom.ext
  intro x
  apply e.injective
  ext i
  simp [F, inc, pr, MonoidHom.finsetProd_apply, ← map_prod, Finset.prod_apply]

/-- Trivial diagonal implies that the underlying ordinary associator is a coboundary. -/
theorem exists_associator_cochain_via_cyclic [Finite G] (v : cocycles G A)
    (diag : ∀ x, v.val.2 x x = 1) : ∃ j : G → G → A, v.val.1 = associatorCoboundary j := by
  let P (f : G →* G) := ∃ j : G → G → A, ∀ x y z,
    v.val.1 (f x) (f y) (f z) = associatorCoboundary j x y z
  have base : P 1 := by
    refine ⟨1, fun x y z => ?_⟩
    simpa [associatorCoboundary] using ((Laws.pentagon v.property).unit_scalars 1 1).symm
  have join (f g : G →* G) (h : P f) (h' : P g) : P (f*g) := by
    obtain ⟨j, hj⟩ := h
    obtain ⟨l, hl⟩ := h'
    let T := f.prod g
    let m x y := interchange v (T x) (T y)
    refine ⟨j*l/m, fun x y z => ?_⟩
    have e := interchange_gauge v (T x) (T y) (T z)
    change v.val.1 (f x) (f y) (f z) * v.val.1 (g x) (g y) (g z) = _ at e
    rw [hj, hl] at e
    have d : associatorCoboundary (interchange v) (T x) (T y) (T z) =
        associatorCoboundary m x y z := by simp only [m, associatorCoboundary, map_mul]
    rw [d] at e
    calc
      _ = (associatorCoboundary j x y z * associatorCoboundary l x y z) /
          associatorCoboundary m x y z := (eq_div_iff_mul_eq').mpr e.symm
      _ = _ := by
        apply Additive.ofMul.injective
        simp only [associatorCoboundary, Pi.mul_apply, Pi.div_apply, ofMul_mul, ofMul_div]
        abel
  have axis (V : Type) [CommGroup V] [Finite V] [IsCyclic V] (i : V →* G) (p : G →* V) :
      P (i.comp p) := by
    obtain ⟨j, hj⟩ := exists_cyclic_associator_cochain (pull i v) (fun x => diag (i x))
    refine ⟨fun x y => j (p x) (p y), fun x y z => ?_⟩
    simpa [associatorCoboundary, pull] using congrFun (congrFun (congrFun hj (p x)) (p y)) (p z)
  obtain ⟨j, hj⟩ := cyclicFactors P base join axis
  exact ⟨j, funext fun x => funext fun y => funext (hj x y)⟩

/-- Every alternating bicharacter on a finite abelian group is the commutator
of a bicharacter. No divisibility of the coefficient group is needed. -/
theorem alternating_commutator [Finite G] (c : G →* G →* A) (diag : ∀ x, c x x = 1) :
    ∃ b : G →* G →* A, ∀ x y, c x y = b y x / b x y := by
  let P (f : G →* G) := ∃ b : G →* G →* A, ∀ x y, c (f x) (f y) = b y x / b x y
  have base : P 1 := ⟨1, by simp⟩
  have skew (x y : G) : c y x = (c x y)⁻¹ := by
    have h := diag (y*x)
    apply eq_inv_of_mul_eq_one_left
    simpa [map_mul, diag, mul_comm] using h
  have join (f g : G →* G) (h : P f) (h' : P g) : P (f*g) := by
    obtain ⟨b, hb⟩ := h
    obtain ⟨b', hb'⟩ := h'
    let cross : G →* G →* A := MonoidHom.mk' (fun x => ((c (f x)).comp g)⁻¹)
      (fun x y => MonoidHom.ext fun z => by simp [mul_comm])
    refine ⟨b*b'*cross, fun x y => ?_⟩
    simp only [MonoidHom.mul_apply, map_mul, hb, hb', cross, MonoidHom.mk'_apply,
      MonoidHom.inv_apply, MonoidHom.comp_apply, skew (f y) (g x)]
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have axis (V : Type) [CommGroup V] [Finite V] [IsCyclic V] (i : V →* G) (p : G →* V) :
      P (i.comp p) := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := V)
    refine ⟨1, fun x y => ?_⟩
    obtain ⟨a, ha⟩ := hg (p x)
    obtain ⟨b, hb⟩ := hg (p y)
    simp [← ha, ← hb, diag]
  exact cyclicFactors P base join axis

/-- A cocycle with trivial trace is an abelian boundary. -/
theorem exists_boundary_via_cyclic [Finite G] (v : cocycles G A) (diag : ∀ x, v.val.2 x x = 1) :
    ∃ j, boundary G A j = v := by
  obtain ⟨j, hj⟩ := exists_associator_cochain_via_cyclic v diag
  let w := v / boundary G A j
  have triv (x y z : G) : w.val.1 x y z = 1 := by
    change v.val.1 x y z / associatorCoboundary j x y z = 1
    simp [hj]
  have h : Laws w.val.1 w.val.2 := w.property
  have right (x y z : G) : w.val.2 x (y*z) = w.val.2 x y * w.val.2 x z := by
    simpa [triv, mul_comm] using h.hexagon_right x y z
  have left (x y z : G) : w.val.2 (x*y) z = w.val.2 x z * w.val.2 y z := by
    simpa [triv] using h.hexagon_left x y z
  let c : G →* G →* A := MonoidHom.mk' (fun x => MonoidHom.mk' (w.val.2 x) (right x))
    (fun x y => MonoidHom.ext (left x y))
  have d (x : G) : c x x = 1 := by
    change v.val.2 x x / (j x x / j x x) = 1
    simp [diag]
  obtain ⟨b, hb⟩ := alternating_commutator c d
  let l x y := b x y
  have e : boundary G A l = w := by
    apply Subtype.ext
    apply Prod.ext
    · funext x y z
      change associatorCoboundary l x y z = w.val.1 x y z
      simp [triv, l, associatorCoboundary, mul_left_comm, mul_comm]
    · exact funext fun x => funext fun y => (hb x y).symm
  exact ⟨l*j, by rw [map_mul, e]; exact div_mul_cancel _ _⟩

/-- EGNO 8.4.9. The trace identifies abelian cohomology with quadratic forms
for every finite abelian grading group and any abelian coefficient group. -/
def traceEquiv [Finite G] : Cohomology G A ≃* quadraticForms G A :=
  MulEquiv.ofBijective (trace G A) ⟨trace_injective, trace_surjective⟩

/-- On a finite group the cyclic and divisible coefficient constructions
are the same equivalence, including their inverses. -/
theorem traceEquiv_eq_of_divisible [Finite G]
    (roots : ∀ (x : A) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x) :
    (traceEquiv : Cohomology G A ≃* quadraticForms G A) = traceEquivOfDivisible G roots :=
  MulEquiv.ext fun _ => rfl

theorem traceEquiv_eq_units [Finite G] {k : Type*} [Field k] [IsAlgClosed k] :
    (traceEquiv : Cohomology G kˣ ≃* quadraticForms G kˣ) = traceEquivUnits G k :=
  MulEquiv.ext fun _ => rfl

end CatLib.AbelianThreeCocycle
