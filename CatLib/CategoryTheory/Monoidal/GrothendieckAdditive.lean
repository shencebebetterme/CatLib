/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.GrothendieckFunctor
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Additive invariants of virtual objects

Evaluate the free ring on objects in the monoid algebra of the skeleton. The
target invariant need only be additive. Tensoring short exact sequences on
both sides supplies precisely the compatibility with the two-sided relations.
-/

@[expose] public section
namespace CatLib.GrothendieckRing
open CategoryTheory Limits MonoidalCategory

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The classes of objects generate the underlying abelian group. -/
theorem span_range_of : Submodule.span ℤ (Set.range (of : C → GrothendieckRing C)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using add_induction_on with
  | h_of X => exact Submodule.subset_span ⟨X, rfl⟩
  | h_add x y hx hy => exact add_mem hx hy
  | h_neg x hx => exact neg_mem hx

/-- A function on objects that is invariant under isomorphism and additive on the short exact
sequences obtained from short exact sequences by tensoring with objects on both sides induces
an additive map on the Grothendieck ring. -/
theorem exists_addMonoidHom_of_shortExact {A : Type*} [AddCommGroup A] (φ : C → A)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y)
    (hex : ∀ S : ShortComplex C, S.ShortExact → ∀ U V : C,
      φ ((U ⊗ S.X₂) ⊗ V) = φ ((U ⊗ S.X₁) ⊗ V) + φ ((U ⊗ S.X₃) ⊗ V)) :
    ∃ m : GrothendieckRing C →+ A, ∀ X : C, m (of X) = φ X := by
  let φ' : Skeleton C → A := fun x => φ ((fromSkeleton C).obj x)
  have hφ' : ∀ X : C, φ' (toSkeleton X) = φ X := fun X =>
    hiso _ _ ⟨fromSkeletonToSkeletonIso X⟩
  let M : MonoidAlgebra ℤ (Skeleton C) →+ A :=
    (Finsupp.liftAddHom fun x => zmultiplesHom A (φ' x)).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hM : ∀ x : Skeleton C, M (MonoidAlgebra.of ℤ _ x) = φ' x := by
    intro x
    simp [M]
  have hof : ∀ U X V : C, MonoidAlgebra.of ℤ _ (toSkeleton U) *
      MonoidAlgebra.of ℤ _ (toSkeleton X) * MonoidAlgebra.of ℤ _ (toSkeleton V) =
      MonoidAlgebra.of ℤ _ (toSkeleton ((U ⊗ X) ⊗ V)) := by
    intro U X V
    rw [← map_mul, ← map_mul, ← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj]
  let P : FreeRing C →+* MonoidAlgebra ℤ (Skeleton C) :=
    FreeRing.lift (fun X => MonoidAlgebra.of ℤ _ (toSkeleton X))
  have hP (X : C) : P (FreeRing.of X) = MonoidAlgebra.of ℤ _ (toSkeleton X) :=
    FreeRing.lift_of _ _
  have hrel : ∀ a b, GrothendieckRelation (C := C) a b →
      ∀ x y, M (x * P a * y) = M (x * P b * y) := by
    intro a b r x y
    cases r with
    | iso e => rw [hP, hP, toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩]
    | unit => rw [hP, ← Skeleton.one_eq, map_one, map_one]
    | tensor U V => rw [hP, Skeleton.toSkeleton_tensorObj, map_mul (MonoidAlgebra.of ℤ _), map_mul P, hP, hP]
    | exactSeq S hS =>
      rw [map_add P, hP, hP, hP]
      induction x using MonoidAlgebra.induction_on with
      | of u =>
        induction y using MonoidAlgebra.induction_on with
        | of v =>
          obtain ⟨U, rfl⟩ : ∃ U, toSkeleton U = u := ⟨_, toSkeleton_fromSkeleton_obj u⟩
          obtain ⟨V, rfl⟩ : ∃ V, toSkeleton V = v := ⟨_, toSkeleton_fromSkeleton_obj v⟩
          rw [mul_add, add_mul, map_add, hof, hof, hof, hM, hM, hM, hφ', hφ', hφ', hex S hS]
        | add y y' hy hy' => rw [mul_add, mul_add, map_add, map_add, hy, hy']
        | smul r y hy => rw [mul_smul_comm, mul_smul_comm, map_zsmul, map_zsmul, hy]
      | add x x' hx hx' =>
        rw [add_mul, add_mul, add_mul, add_mul, map_add, map_add, hx, hx']
      | smul r x hx =>
        rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_zsmul, map_zsmul,
          hx]
  have hRel : ∀ a b, RingQuot.Rel (GrothendieckRelation (C := C)) a b →
      ∀ x y, M (x * P a * y) = M (x * P b * y) := by
    intro a b h
    induction h with
    | of h => exact hrel _ _ h
    | add_left _ ih =>
      intro x y
      rw [map_add P, map_add P, mul_add, add_mul, mul_add, add_mul, map_add, map_add, ih]
    | mul_left _ ih =>
      intro x y
      rw [map_mul P, map_mul P, ← mul_assoc, ← mul_assoc, mul_assoc _ _ y, mul_assoc _ _ y, ih]
    | mul_right _ ih =>
      intro x y
      rw [map_mul P, map_mul P, ← mul_assoc, ← mul_assoc, ih]
  let q := RingQuot.mkRingHom (GrothendieckRelation (C := C))
  let f : GrothendieckRing C → A := fun z =>
    Quot.lift (fun a => M (P a)) (fun a b h => by simpa using hRel a b h 1 1) z.toQuot
  have hf : ∀ a, f (q a) = M (P a) := by
    intro a
    simp only [f, q, RingQuot.mkRingHom_def]
    rfl
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_ }, fun X => ?_⟩
  · rw [← map_zero q, hf, map_zero, map_zero]
  · intro x y
    obtain ⟨a, rfl⟩ := RingQuot.mkRingHom_surjective _ x
    obtain ⟨b, rfl⟩ := RingQuot.mkRingHom_surjective _ y
    rw [← map_add, hf, hf, hf, map_add, map_add]
  · change f (q (FreeRing.of X)) = _
    rw [hf, hP, hM, hφ']

end CatLib.GrothendieckRing
