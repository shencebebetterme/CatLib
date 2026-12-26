/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.GrothendieckAdditive
public import CatLib.FusionRing.PerronFrobenius.SpanningFamily
public import CatLib.TensorCategory.Existence
public import CatLib.CategoryTheory.Monoidal.GrothendieckFunctor

@[expose] public section
open CatLib
/-!
# Simple classes span the Grothendieck ring

For an abelian monoidal category in which every object has finite length, the classes of the
simple objects generate the Grothendieck ring as an abelian group, and the class of every object
is a sum of classes of simple objects. No uniqueness of composition series is used.

As a consequence, in a category with finitely many simple objects up to isomorphism, a ring
homomorphism from the Grothendieck ring to the reals that is positive on the classes of the
simple objects computes the largest non-negative real eigenvalue of left multiplication by the
class of any object.

* `CatLib.GrothendieckRing.of_isZero`: the class of a zero object is zero.
* `CatLib.GrothendieckRing.span_range_of`: the classes of objects span.
* `CatLib.GrothendieckRing.mk_mem_closure_simpleClasses`: the class of an object of finite
  length is a sum of classes of simple objects.
* `CatLib.GrothendieckRing.span_simpleClasses`: the classes of simple objects span.
* `CatLib.GrothendieckRing.perronEigenvalue_mk_eq_of_ringHom_pos`: the computation of the
  largest eigenvalue from a positive character.
-/

namespace CatLib.GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

end ZeroMorphisms

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- One step of a composition series in the Grothendieck ring: if `i : X ⟶ Y` is a
monomorphism with cokernel `p : Y ⟶ Z`, then `[Y] = [X] + [Z]`. -/
theorem mk_eq_add_of_mono_of_isColimit {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0)
    [Mono i] (hp : IsColimit (CokernelCofork.ofπ p w)) :
    (of Y : GrothendieckRing C) = of X + of Z := by
  have hepi : Epi p := epi_of_isColimit_cofork hp
  have hS : (ShortComplex.mk i p w).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp) ‹_› hepi
  exact of_shortExact _ hS

/-- The class of an object of finite length is a sum of classes of simple objects. -/
theorem mk_mem_closure_simpleClasses {Y : C} (h : HasFiniteLength Y) :
    (of Y : GrothendieckRing C) ∈ AddSubmonoid.closure (simpleClasses C) := by
  obtain ⟨s⟩ := h
  induction s with
  | zero hX =>
    rw [of_isZero hX]
    exact zero_mem _
  | snoc S h hZ _ ih =>
    rw [of_shortExact S h]
    exact add_mem ih (AddSubmonoid.subset_closure ⟨_, hZ, rfl⟩)

/-- If every object has finite length, the classes of the simple objects span the Grothendieck
ring as an abelian group. -/
theorem span_simpleClasses (hC : ∀ X : C, HasFiniteLength X) :
    Submodule.span ℤ (simpleClasses C) = ⊤ := by
  rw [eq_top_iff, ← span_range_of, Submodule.span_le]
  rintro _ ⟨X, rfl⟩
  exact AddSubmonoid.closure_induction (motive := fun x _ => x ∈ Submodule.span ℤ (simpleClasses C))
    (fun x hx => Submodule.subset_span hx) (zero_mem _) (fun x y _ _ hx hy => add_mem hx hy)
    (mk_mem_closure_simpleClasses (hC X))

variable {n : ℕ} (S : Fin n → C)

/-- If every simple object is isomorphic to a member of the family `S`, the class of an object
of finite length is a combination of the classes `[S i]` with coefficients in `ℕ`. -/
theorem exists_mk_eq_sum_nsmul (hS : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {Y : C}
    (h : HasFiniteLength Y) :
    ∃ c : Fin n → ℕ, (of Y : GrothendieckRing C) = ∑ i, c i • of (S i) := by
  refine AddSubmonoid.closure_induction
    (motive := fun x _ => ∃ c : Fin n → ℕ, x = ∑ i, c i • (of (S i) : GrothendieckRing C))
    ?_ ⟨0, by simp⟩ ?_ (mk_mem_closure_simpleClasses h)
  · rintro x ⟨X, hX, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := hS X hX
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul, of_iso e]
  · rintro x y _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩

/-- If every object has finite length and every simple object is isomorphic to a member of the
family `S`, the classes `[S i]` span the Grothendieck ring as an abelian group. -/
theorem span_range_mk_family (hC : ∀ X : C, HasFiniteLength X)
    (hS : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    Submodule.span ℤ (Set.range fun i => (of (S i) : GrothendieckRing C)) = ⊤ := by
  rw [eq_top_iff, ← span_range_of, Submodule.span_le]
  rintro _ ⟨X, rfl⟩
  obtain ⟨c, hc⟩ := exists_mk_eq_sum_nsmul S hS (hC X)
  rw [hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← natCast_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The largest eigenvalue of multiplication by a class, from a positive character.** Let `C`
be an abelian monoidal category in which every object has finite length and every simple object
is isomorphic to a member of the finite family `S`. If `χ` is a ring homomorphism from the
Grothendieck ring to the reals with `χ [S i] > 0` for all `i`, then for every object `X` the
largest non-negative real eigenvalue of left multiplication by `[X]` on `ℝ ⊗ Gr(C)` is
`χ [X]`. -/
theorem perronEigenvalue_mk_eq_of_ringHom_pos (hC : ∀ X : C, HasFiniteLength X)
    (hS : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (χ : GrothendieckRing C →+* ℝ)
    (hχ : ∀ i, 0 < χ (of (S i))) (X : C) :
    ZPlusRingB.perronEigenvalue (of X : GrothendieckRing C) = χ (of X) := by
  choose c hc using fun j => exists_mk_eq_sum_nsmul S hS (hC (X ⊗ S j))
  refine ZPlusRingB.perronEigenvalue_eq_of_ringHom_pos_of_span
    (fun i => (of (S i) : GrothendieckRing C)) (span_range_mk_family S hC hS) (of X)
    (Matrix.of fun i j => c j i) (fun j => ?_) χ hχ
  rw [← of_tensor, hc j]
  rfl

end Abelian

end CatLib.GrothendieckRing
