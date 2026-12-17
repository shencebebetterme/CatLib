/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MinimumAlgebra
public import CatLib.FusionCategory.Frobenius.LocalIndex

/-! # Restricting internal ends to a parabolic

An action and a simple in it give a separable internal end. Restricting
the action to a fusion subcategory projects the carrier onto the summands
supported there. The projected algebra remains separable upon inclusion
into the ambient category. This realizes an induced module category with
the prescribed diagonal.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Actions
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Matrix
open Frobenius.Local
open scoped MonoidalLeftAction Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The right generator rules evaluate the full table on reduced words. -/
theorem table_eq_paths {T : FusionTable 24} {d} (laws : T.Laws 0 d)
    (rule : ∀ v c j, T v (generator c) j = rank24.N c v j)
    (v w j : Fin 24) : T v w j = rank24.paths (word w) v j := by
  let R := fun a => Matrix.of fun i k => (T i a k : ℤ)
  have base : R 0 = 1 := by
    ext i k
    simp [R, laws.rightUnit, Matrix.one_apply]
  have mul (a c) : R a * R (generator c) = R (rank24.mate c a) +
      if rank24.height (rank24.mate c a) < rank24.height a then R a else 0 := by
    ext i k
    rw [Matrix.mul_apply]
    change (∑ b, (T i a b : ℤ) * (T b (generator c) k : ℤ)) = _
    simp only [← Nat.cast_mul, ← Nat.cast_sum, laws.assoc i a (generator c) k]
    rw [Matrix.add_apply]
    simp only [rule, Triple.N, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    by_cases h : rank24.height (rank24.mate c a) < rank24.height a <;>
      simp [h, ite_mul, R]
  have act (u : List Color) (i) : Regular.act R u i j = (rank24.product u i j : ℤ) := by
    induction u generalizing i with
    | nil => simp [Regular.act, Triple.product, Matrix.one_apply]
    | cons c u ih =>
      change (R (generator c) * Regular.act R u) i j =
        ((rank24.N c * rank24.product u) i j : ℤ)
      rw [Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [ih, Nat.cast_mul]; simp [R, rule]
  have h := act (word w) v
  rw [Regular.act_word R base mul, Triple.product_apply] at h
  exact Nat.cast_injective (R := ℤ) h

universe v
variable {C : Type*} [Category.{v} C] [FusionCategory ℂ C]

/-- Only the multiplicities indexed by the fusion subcategory survive. -/
theorem supported_part_multiplicity [Fintype (SimpleClass C)]
    (E : ClosedSimpleClasses ℂ C) (H : C) (i : SimpleClass C) :
    Module.finrank ℂ (i.rep ⟶ (E.supportedPart H).obj) =
      if E.mem i then Module.finrank ℂ (i.rep ⟶ H) else 0 := by
  let p := E.supportedPart H
  split
  · rename_i hi
    have bij : Function.Bijective (Linear.rightComp ℂ i.rep p.ι) :=
      ⟨fun _ _ h => (cancel_mono p.ι).mp h, fun f => p.factors ((E.simple_rep i).mpr hi) f⟩
    exact (LinearEquiv.ofBijective _ bij).finrank_eq
  · rename_i hi
    by_contra h
    exact hi (p.supported i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero h)))

variable {M : Type*} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]

/-- The algebra on the restricted internal end is separable in the ambient
category. No indecomposability assumption on the restriction is needed. -/
theorem parabolic_algebra [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)
    (ss : ∀ x : M, IsFiniteSemisimple x) (m : SimpleClass M) :
    ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧
      ∀ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ A.X) =
        if E.mem i then Module.finrank ℂ (m.rep ⟶ i.rep ⊙ₗ m.rep) else 0 := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let h (x : M) := fusionWitness (C := C) ℂ m.rep x
  let b (x : M) := restrictedHom E (h x)
  let D := endAlgebra (b m.rep)
  refine ⟨E.property.ι.mapMon.obj D, (separable_endAlgebra ℂ b ss).map E.property.ι D.X, ?_⟩
  intro i
  let : (actionRight C m.rep).Additive := Functor.additive_of_preserves_binary_products _
  change Module.finrank ℂ (i.rep ⟶ (E.supportedPart (fusionObject ℂ m.rep m.rep)).obj) = _
  rw [supported_part_multiplicity, (actingHomLinearEquiv ℂ (h m.rep) i.rep).finrank_eq,
    ← (ss _).finrank_simple_swap ℂ m]

variable (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

include unit fusion in
/-- A finite subset of the simple labels closed under the Hecke path
rule determines a fusion subcategory of the given category. -/
theorem parabolic_of_labels (S : Finset (Fin 24)) (one : 0 ∈ S)
    (closed : ∀ i ∈ S, ∀ j ∈ S, ∀ k, rank24.paths (word j) i k ≠ 0 → k ∈ S) :
    ∃ E : ClosedSimpleClasses ℂ C, ∀ i, E.mem (e i) ↔ i ∈ S := by
  let := SimpleClass.fintype ℂ C
  have laws := categoryTable_laws ℂ e
  rw [← unit, Equiv.symm_apply_apply] at laws
  let P (i : SimpleClass C) := e.symm i ∈ S
  have base : P (fusionUnitClass ℂ) := by simpa [P, ← unit] using one
  have mul (i j k) (a : P i) (b : P j)
      (h : fusionMultiplicity ℂ i.rep j.rep k.rep ≠ 0) : P k := by
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    obtain ⟨z, rfl⟩ := e.surjective k
    simp only [P, Equiv.symm_apply_apply] at a b ⊢
    exact closed x a y b z (by rw [← table_eq_paths laws fusion]; exact h)
  exact ⟨ClosedSimpleClasses.ofTensorClosed ℂ P base mul, fun i => by
    change P (e i) ↔ i ∈ S
    simp [P]⟩

include unit fusion sd in
/-- A simple of an actual action yields a new lift if its diagonal on
a parabolic agrees with the predicted internal end of the new row. -/
theorem Model.lift_of_restricted_diagonal [Fintype (SimpleClass M)]
    (ss : ∀ x : M, IsFiniteSemisimple x) (r s : Model)
    (g : Fin r.rank ≃ SimpleClass M)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (r.triple.N c i j : ℤ))
    (S : Finset (Fin 24)) (one : 0 ∈ S)
    (closed : ∀ i ∈ S, ∀ j ∈ S, ∀ k, rank24.paths (word j) i k ≠ 0 → k ∈ S)
    (m : Fin r.rank) (entries : ∀ i,
      (if i ∈ S then r.triple.paths (word i) m m else 0) = s.profile i) :
    s.HasLift e := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨E, mem⟩ := parabolic_of_labels e unit fusion S one closed
  obtain ⟨A, sep, mult⟩ := parabolic_algebra E ss (g m)
  let u : (e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  have obj (i) : Module.finrank ℂ ((e i).rep ⟶ A.X) = s.profile i := by
    have t := r.product_of_action ℂ e u fusion ss g hg i m m
    rw [Triple.product_apply] at t
    have q : Module.finrank ℂ ((g m).rep ⟶ (e i).rep ⊙ₗ (g m).rep) =
        r.triple.paths (word i) m m := Nat.cast_injective (R := ℤ) t
    rw [mult, q]
    by_cases a : i ∈ S <;> simpa only [mem, a, ite_true, ite_false] using entries i
  exact (s.hasLift_iff e unit sd fusion).mpr ⟨A, sep,
    (Linear.homCongr ℂ u.symm (Iso.refl _)).finrank_eq.trans ((obj 0).trans s.profile_unit), obj⟩

include unit fusion sd in
/-- Existence transfers from one row to another by restricting a diagonal. -/
theorem Model.transfer (r s : Model) (S : Finset (Fin 24)) (one : 0 ∈ S)
    (closed : ∀ i ∈ S, ∀ j ∈ S, ∀ k, rank24.paths (word j) i k ≠ 0 → k ∈ S)
    (m : Fin r.rank) (entries : ∀ i,
      (if i ∈ S then r.triple.paths (word i) m m else 0) = s.profile i)
    (lift : r.HasLift e) : s.HasLift e := by
  obtain ⟨N, cat, ab, lin, fin, act, lm, ss, _, g, hg⟩ := lift
  let := SimpleClass.fintype ℂ N
  exact r.lift_of_restricted_diagonal e unit sd fusion ss s g hg S one closed m entries

end CatLib.MoritaClassification.Actions
