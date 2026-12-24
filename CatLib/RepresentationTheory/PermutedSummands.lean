/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:04:45 +08:00
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.GroupAction.Defs

/-! # Fixed vectors in a direct sum with permuted summands

Restriction to one summand per orbit identifies fixed vectors with families
of vectors fixed by the respective stabilizers. Only the label set has to be
finite. In particular the acting group may be a central extension by scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.PermutedSummands
open MulAction Representation
open scoped Classical

variable {k G I W : Type*} [CommRing k] [Group G] [MulAction G I]
  [AddCommGroup W] [Module k W] {A : I → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  (ρ : Representation k G W) (e : (∀ i, A i) ≃ₗ[k] W)

/-- The copy of `A i` in `W`. -/
def inclusion (i : I) : A i →ₗ[k] W :=
  e.toLinearMap.comp (LinearMap.single k A i)

theorem inclusion_injective (i : I) : Function.Injective (inclusion e i) := by
  intro x y h
  have eq : (Pi.single i x : ∀ i, A i) = Pi.single i y := e.injective h
  simpa using congrFun eq i

/-- The action carries the summand `A i` into the summand `A (g • i)`. -/
def Permutes : Prop :=
  ∀ (g : G) (i : I) (x : A i), ∃ y, ρ g (inclusion e i x) = inclusion e (g • i) y

/-- The vectors in the given summand fixed by its stabilizer. -/
def fixed (i : I) : Submodule k (A i) where
  carrier := {x | ∀ g : G, g • i = i → ρ g (inclusion e i x) = inclusion e i x}
  zero_mem' := by intro g _; simp
  add_mem' := by intro x y hx hy g hg; simp only [map_add, hx g hg, hy g hg]
  smul_mem' := by intro r x hx g hg; simp only [map_smul, hx g hg]

/-- The projection of `W` onto the given summand along all the others. -/
def component (i : I) : Module.End k W :=
  (inclusion e i).comp ((LinearMap.proj i).comp e.symm.toLinearMap)

@[simp] theorem component_same (i : I) (x : A i) :
    component e i (inclusion e i x) = inclusion e i x := by
  change inclusion e i (e.symm (e (Pi.single i x)) i) = _
  rw [e.symm_apply_apply, Pi.single_eq_same]

theorem component_other {i j : I} (h : i ≠ j) (x : A j) :
    component e i (inclusion e j x) = 0 := by
  change inclusion e i (e.symm (e (Pi.single j x)) i) = _
  rw [e.symm_apply_apply, Pi.single_eq_of_ne h, map_zero]

variable [Fintype I]

theorem sum_component (x : W) : ∑ i, component e i x = x := by
  change ∑ i, e (Pi.single i (e.symm x i)) = x
  rw [← map_sum, Finset.univ_sum_single, e.apply_symm_apply]

variable {ρ e}

/-- The projections transform by the same permutation as the summands. -/
theorem Permutes.component_smul (h : Permutes ρ e) (g : G) (i : I) (x : W) :
    component e (g • i) (ρ g x) = ρ g (component e i x) := by
  conv => lhs; pattern x; rw [← sum_component e x]
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · obtain ⟨y, hy⟩ := h g i (e.symm x i)
    change component e (g • i) (ρ g (inclusion e i (e.symm x i))) = ρ g (inclusion e i (e.symm x i))
    rw [hy, component_same]
  · intro j _ hj
    obtain ⟨y, hy⟩ := h g j (e.symm x j)
    change component e (g • i) (ρ g (inclusion e j (e.symm x j))) = 0
    rw [hy, component_other e (fun eq => hj (MulAction.injective g eq.symm))]
  · simp

local notation "Ω" => orbitRel.Quotient G I

/-- Retain only the coordinate at `o.out` for each orbit `o`. -/
def restrict (h : Permutes ρ e) : ρ.invariants →ₗ[k] (∀ o : Ω, fixed ρ e o.out) where
  toFun x o := ⟨e.symm x.val o.out, by
    intro g hg
    change ρ g (component e o.out x.val) = component e o.out x.val
    rw [← h.component_smul, hg, x.property g]⟩
  map_add' := by intro x y; funext o; apply Subtype.ext; simp
  map_smul' := by intro r x; funext o; apply Subtype.ext; simp

omit [Fintype I] in
private theorem move_exists (G : Type*) [Group G] [MulAction G I] (i : I) :
    ∃ g : G, g • (⟦i⟧ : orbitRel.Quotient G I).out = i :=
  Quotient.exact (Quotient.out_eq (⟦i⟧ : orbitRel.Quotient G I)).symm

variable (ρ e) (y : ∀ o : orbitRel.Quotient G I, fixed ρ e o.out)

private def translate (i : I) : W :=
  ρ (Classical.choose (move_exists G i)) (inclusion e _ (y ⟦i⟧).val)

omit [Fintype I] in
private theorem translate_eq (i : I) (o : Ω) (g : G) (hg : g • o.out = i) :
    translate ρ e y i = ρ g (inclusion e _ (y o).val) := by
  have eq : (⟦i⟧ : Ω) = o := by
    rw [← hg, orbitRel.Quotient.quotient_smul_eq, o.out_eq]
  subst o
  let t := Classical.choose (move_exists G i)
  have ht : t • (⟦i⟧ : Ω).out = i := Classical.choose_spec (move_exists G i)
  have hs : (g⁻¹ * t) • (⟦i⟧ : Ω).out = (⟦i⟧ : Ω).out := by
    rw [mul_smul, ht, inv_smul_eq_iff, hg]
  have a := congrArg (ρ g) ((y ⟦i⟧).property _ hs)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at a
  exact a

omit [Fintype I] in
private theorem translate_smul (g : G) (i : I) :
    ρ g (translate ρ e y i) = translate ρ e y (g • i) := by
  obtain ⟨t, ht⟩ := move_exists G i
  rw [translate_eq ρ e y i ⟦i⟧ t ht, translate_eq ρ e y (g • i) ⟦i⟧ (g * t)
    (by rw [mul_smul, ht]), map_mul, Module.End.mul_apply]

variable {ρ e}

omit [Fintype I] in
private theorem translate_mem (h : Permutes ρ e) (i : I) :
    ∃ x, translate ρ e y i = inclusion e i x := by
  obtain ⟨t, ht⟩ := move_exists G i
  rw [translate_eq ρ e y i ⟦i⟧ t ht]
  have a := h t _ (y ⟦i⟧).val
  rw [ht] at a
  exact a

theorem restrict_surjective (h : Permutes ρ e) : Function.Surjective (restrict h) := by
  intro z
  have inv : ∑ i, translate ρ e z i ∈ ρ.invariants := by
    intro g
    simp only [map_sum, translate_smul]
    exact Equiv.sum_comp (MulAction.toPerm g) _
  refine ⟨⟨_, inv⟩, ?_⟩
  funext o
  apply Subtype.ext
  apply inclusion_injective e o.out
  change component e o.out (∑ i, translate ρ e z i) = inclusion e _ (z o).val
  rw [map_sum, Finset.sum_eq_single o.out]
  · rw [translate_eq ρ e z o.out o 1 (one_smul G _), map_one, Module.End.one_apply,
      component_same]
  · intro i _ hi
    obtain ⟨x, hx⟩ := translate_mem z h i
    rw [hx, component_other e (Ne.symm hi)]
  · simp

theorem restrict_injective (h : Permutes ρ e) : Function.Injective (restrict h) := by
  intro x z eq
  apply Subtype.ext
  rw [← sum_component e x.val, ← sum_component e z.val]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, hg⟩ := move_exists G i
  have a : component e (⟦i⟧ : Ω).out x.val = component e (⟦i⟧ : Ω).out z.val :=
    congrArg (fun v => inclusion e _ v) (congrArg Subtype.val (congrFun eq ⟦i⟧))
  have b := congrArg (ρ g) a
  rw [← h.component_smul, ← h.component_smul, hg, x.property g, z.property g] at b
  exact b

/-- Orbitwise Frobenius reciprocity for a representation with permuted
summands. The inverse translates each stabilizer-fixed vector and sums. -/
def invariantsEquiv (h : Permutes ρ e) : ρ.invariants ≃ₗ[k] (∀ o : Ω, fixed ρ e o.out) :=
  LinearEquiv.ofBijective (restrict h) ⟨restrict_injective h, restrict_surjective h⟩

section Intertwiners
variable {V : Type*} [AddCommGroup V] [Module k V] (τ : Representation k G V)

/-- Apply a direct sum decomposition to the target of a linear map. -/
def onHom (V : Type*) [AddCommGroup V] [Module k V] (e : (∀ i, A i) ≃ₗ[k] W) :
    (∀ i, V →ₗ[k] A i) ≃ₗ[k] (V →ₗ[k] W) :=
  (LinearEquiv.linearMapPi k).trans ((LinearEquiv.refl k V).arrowCongr e)

omit [Fintype I] in
@[simp] theorem onHom_inclusion_apply (i : I) (f : V →ₗ[k] A i) (x : V) :
    inclusion (onHom V e) i f x = inclusion e i (f x) := by
  change e (fun j => (Pi.single i f : ∀ i, V →ₗ[k] A i) j x) = e (Pi.single i (f x))
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype I] in
theorem Permutes.linHom (h : Permutes ρ e) :
    Permutes (τ.linHom ρ) (onHom V e) := by
  intro g i f
  let p := (τ.linHom ρ) g (inclusion (onHom V e) i f)
  refine ⟨(LinearMap.proj (g • i)).comp (e.symm.toLinearMap.comp p), ?_⟩
  apply LinearMap.ext
  intro v
  rw [onHom_inclusion_apply]
  change p v = component e (g • i) (p v)
  have eq : p v = ρ g (inclusion e i (f (τ g⁻¹ v))) := by
    simp only [p, linHom_apply, LinearMap.comp_apply, onHom_inclusion_apply]
  obtain ⟨_, hy⟩ := h g i (f (τ g⁻¹ v))
  rw [eq, hy, component_same]

omit [Fintype I] in
/-- Being fixed under conjugation by the stabilizer is the local intertwining condition. -/
theorem mem_fixed_onHom (i : I) (f : V →ₗ[k] A i) :
    f ∈ fixed (τ.linHom ρ) (onHom V e) i ↔
      ∀ (g : G), g • i = i → ∀ v, inclusion e i (f (τ g v)) = ρ g (inclusion e i (f v)) := by
  constructor
  · intro hf g hg v
    have a := LinearMap.congr_fun (hf g hg) (τ g v)
    simpa [linHom_apply] using a.symm
  · intro hf g hg
    apply LinearMap.ext
    intro v
    simpa [linHom_apply] using (hf g hg (τ g⁻¹ v)).symm

/-- Frobenius reciprocity in each orbit, as a linear equivalence on
intertwiners. At an orbit representative take the corresponding coordinate
of each output vector. -/
def intertwiningEquiv (h : Permutes ρ e) : IntertwiningMap τ ρ ≃ₗ[k]
    (∀ o : Ω, fixed (τ.linHom ρ) (onHom V e) o.out) :=
  (invariantsEquivIntertwiningMap τ ρ).symm.trans (invariantsEquiv (h.linHom τ))

@[simp] theorem intertwiningEquiv_apply (h : Permutes ρ e) (f : IntertwiningMap τ ρ)
    (o : Ω) (v : V) : (intertwiningEquiv τ h f o).val v = e.symm (f v) o.out := rfl

end Intertwiners

omit [Fintype I] in
/-- A nonzero stabilizer-fixed vector transports to any summand in the
same orbit. This permits tests at arbitrary labels. -/
theorem Permutes.nontrivial_fixed_smul (h : Permutes ρ e) (i : I) (g : G)
    (nz : Nontrivial (fixed ρ e i)) : Nontrivial (fixed ρ e (g • i)) := by
  obtain ⟨x, hx⟩ := (nontrivial_iff_exists_ne 0).mp nz
  obtain ⟨y, hy⟩ := h g i x.val
  have fy : y ∈ fixed ρ e (g • i) := by
    intro t ht
    have he : (g⁻¹ * (t * g)) • i = i := by rw [mul_smul, mul_smul, ht, inv_smul_smul]
    have a := congrArg (ρ g) (x.property _ he)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at a
    rw [← hy, ← Module.End.mul_apply, ← map_mul]
    exact a
  refine (nontrivial_iff_exists_ne 0).mpr ⟨⟨y, fy⟩, fun h0 => hx ?_⟩
  have ey : y = 0 := congrArg Subtype.val h0
  apply Subtype.ext
  apply inclusion_injective e i
  have a := congrArg (ρ g⁻¹) hy
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    ey, map_zero, map_zero] at a
  exact a.trans (map_zero (inclusion e i)).symm

theorem Permutes.nontrivial_invariants_iff (h : Permutes ρ e) :
    Nontrivial ρ.invariants ↔ ∃ i : I, Nontrivial (fixed ρ e i) := by
  rw [(invariantsEquiv h).toEquiv.nontrivial_congr]
  constructor
  · rintro ⟨x, y, ne⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.mp ne
    exact ⟨o.out, ⟨x o, y o, ho⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨g, hg⟩ := move_exists G i
    have : Nontrivial (fixed ρ e (⟦i⟧ : Ω).out) := by
      have ht := h.nontrivial_fixed_smul i g⁻¹ hi
      rw [inv_smul_eq_iff.mpr hg.symm] at ht
      exact ht
    exact Pi.nontrivial_at (⟦i⟧ : Ω)

end CatLib.PermutedSummands
