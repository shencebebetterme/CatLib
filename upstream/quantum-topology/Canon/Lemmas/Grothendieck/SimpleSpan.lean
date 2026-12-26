/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.PerronFrobenius.Basic
public import Canon.RingTheory.FrobeniusPerronDim
public import Canon.TensorCat.Basic
public import Canon.TensorCat.Grothendieck
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section
/-! # Simple classes span the Grothendieck ring -/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The class of a zero object in the Grothendieck ring is zero. -/
theorem mk_eq_zero_of_isZero {X : C} (h : IsZero X) : (mk X : GrothendieckRing C) = 0 := by
  have hS : (ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) zero_comp).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ h) (h.mono _) (h.epi _)
  have h1 : (mk X : GrothendieckRing C) = mk X + mk X := mk_shortExact hS
  exact (left_eq_add.mp h1)

/-- Every element of the Grothendieck ring is an integer combination of classes of objects. -/
theorem span_range_mk : Submodule.span ℤ (Set.range (mk : C → GrothendieckRing C)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := RingQuot.mkRingHom_surjective (GrothendieckRing.Rel C) x
  induction f using MonoidAlgebra.induction_on with
  | of g =>
    refine Submodule.subset_span ⟨(fromSkeleton C).obj g, ?_⟩
    unfold mk ofMonoidAlgebra
    rw [toSkeleton_fromSkeleton_obj]
    rfl
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | smul r f hf =>
    have h1 : (r • f : MonoidAlgebra ℤ (Skeleton C)) = (r : MonoidAlgebra ℤ (Skeleton C)) * f := by
      rw [zsmul_eq_mul]
    rw [h1, map_mul, map_intCast, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ _ hf

end ZeroMorphisms

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- One step of a composition series in the Grothendieck ring: if `i : X ⟶ Y` is a
monomorphism with cokernel `p : Y ⟶ Z`, then `[Y] = [X] + [Z]`. -/
theorem mk_eq_add_of_mono_of_isColimit {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0)
    [Mono i] (hp : IsColimit (CokernelCofork.ofπ p w)) :
    (mk Y : GrothendieckRing C) = mk X + mk Z := by
  have hepi : Epi p := epi_of_isColimit_cofork hp
  have hS : (ShortComplex.mk i p w).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp) ‹_› hepi
  exact mk_shortExact hS

/-- The class of an object of finite length is a sum of classes of simple objects. -/
theorem mk_mem_closure_simpleClasses {Y : C} (h : HasFiniteLength Y) :
    (mk Y : GrothendieckRing C) ∈ AddSubmonoid.closure (simpleClasses C) := by
  induction h with
  | zero X hX =>
    rw [mk_eq_zero_of_isZero hX]
    exact zero_mem _
  | step i p w hi hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    rw [mk_eq_add_of_mono_of_isColimit i p w hp]
    exact add_mem ih (AddSubmonoid.subset_closure ⟨_, hZ, rfl⟩)

/-- If every object has finite length, the classes of the simple objects span the Grothendieck
ring as an abelian group. -/
theorem span_simpleClasses (hC : ∀ X : C, HasFiniteLength X) :
    Submodule.span ℤ (simpleClasses C) = ⊤ := by
  rw [eq_top_iff, ← span_range_mk, Submodule.span_le]
  rintro _ ⟨X, rfl⟩
  exact AddSubmonoid.closure_induction (motive := fun x _ => x ∈ Submodule.span ℤ (simpleClasses C))
    (fun x hx => Submodule.subset_span hx) (zero_mem _) (fun x y _ _ hx hy => add_mem hx hy)
    (mk_mem_closure_simpleClasses (hC X))

variable {n : ℕ} (S : Fin n → C)

/-- If every simple object is isomorphic to a member of the family `S`, the class of an object
of finite length is a combination of the classes `[S i]` with coefficients in `ℕ`. -/
theorem exists_mk_eq_sum_nsmul (hS : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {Y : C}
    (h : HasFiniteLength Y) :
    ∃ c : Fin n → ℕ, (mk Y : GrothendieckRing C) = ∑ i, c i • mk (S i) := by
  refine AddSubmonoid.closure_induction
    (motive := fun x _ => ∃ c : Fin n → ℕ, x = ∑ i, c i • (mk (S i) : GrothendieckRing C))
    ?_ ⟨0, by simp⟩ ?_ (mk_mem_closure_simpleClasses h)
  · rintro x ⟨X, hX, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := hS X hX
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul, mk_eq_of_iso e]
  · rintro x y _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩

end Abelian

end GrothendieckRing

end TensorCat
