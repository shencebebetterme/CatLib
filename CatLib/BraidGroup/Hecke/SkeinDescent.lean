/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Hecke/SkeinDescent, Lemmas/Hecke/IsOcneanuTrace.
-/
module

public import CatLib.BraidGroup.Hecke.OcneanuTrace
public import CatLib.BraidGroup.Hecke.Representation
public import CatLib.BraidGroup.MarkovNormalization

@[expose] public section

/-!
# Linear descent of skein functions

Right translation on the module of solutions satisfies the Hecke quadratic relation.
The universal property of the braid representation therefore yields a linear functional
on the Hecke algebra, uniquely determined by its values on braids.
-/

open CatLib CatLib.ArtinBraid
namespace CatLib.HeckeAlgebra

variable {R : Type*} [CommRing R] (a : R) (n : ℕ)

/-- The Hecke algebra is spanned by the images of the braids under a monoid homomorphism that
sends the Artin generators to the generators. -/
theorem span_range_of_map_σ (π : GroupOn n →* CatLib.HeckeAlgebra R a 1 n)
    (hπ : ∀ i, π (GroupOn.σ i) = T a 1 i) : Submodule.span R (Set.range π) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Induced.induction_left with
  | h1 => exact Submodule.subset_span ⟨1, map_one π⟩
  | hadd x y hx hy => exact Submodule.add_mem _ hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx
  | hmul i x hx =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, rfl⟩ := hy
      exact Submodule.subset_span ⟨GroupOn.σ i * β, by rw [map_mul, hπ]⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- Two linear maps on the Hecke algebra that agree on the images of all braids are equal. -/
theorem linearMap_ext_of_map_σ {M : Type*} [AddCommMonoid M] [Module R M]
    (π : GroupOn n →* CatLib.HeckeAlgebra R a 1 n) (hπ : ∀ i, π (GroupOn.σ i) = T a 1 i)
    {f g : CatLib.HeckeAlgebra R a 1 n →ₗ[R] M} (h : ∀ β : GroupOn n, f (π β) = g (π β)) :
    f = g := by
  apply LinearMap.ext_on (span_range_of_map_σ a n π hπ)
  rintro _ ⟨β, rfl⟩
  exact h β

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The module of the functions `f` on the braid group that satisfy the skein relation
`f (x σᵢ y) - f (x σᵢ⁻¹ y) = a • f (x y)`. -/
def skeinFunctions : Submodule R (GroupOn n → M) where
  carrier := {f | ∀ (x y : GroupOn n) (i : Fin (n - 1)),
    f (x * GroupOn.σ i * y) - f (x * (GroupOn.σ i)⁻¹ * y) = a • f (x * y)}
  add_mem' {f g} hf hg x y i := by
    simp only [Pi.add_apply, smul_add, ← hf x y i, ← hg x y i]
    abel
  zero_mem' x y i := by simp
  smul_mem' r f hf x y i := by
    simp only [Pi.smul_apply, ← smul_sub, hf x y i, smul_comm r a]

/-- Right translation by a braid, on the functions that satisfy the skein relation. -/
def skeinTranslate : GroupOn n →* Module.End R (skeinFunctions (M := M) a n) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun x y i => by
        simpa only [mul_assoc] using f.2 x (y * g) i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    simp [mul_assoc]

theorem skeinTranslate_apply (g : GroupOn n) (f : skeinFunctions (M := M) a n)
    (x : GroupOn n) : (skeinTranslate a n g f).1 x = f.1 (x * g) :=
  rfl

/-- The action of the Hecke algebra on the functions that satisfy the skein relation: the
generator `T i` acts as right translation by `σ i`. -/
noncomputable def skeinAction :
    CatLib.HeckeAlgebra R a 1 n →ₐ[R] Module.End R (skeinFunctions (M := M) a n) :=
  liftBraid a 1 (skeinTranslate a n) fun i => by
    ext f x
    have := f.2 x (GroupOn.σ i) i
    rw [inv_mul_cancel_right, sub_eq_iff_eq_add] at this
    simp [skeinTranslate_apply, GroupOn.σ] at this ⊢
    exact this

/-- The image of a braid acts as right translation by the braid. -/
theorem skeinAction_apply_of_map_σ (π : GroupOn n →* CatLib.HeckeAlgebra R a 1 n)
    (hπ : ∀ i, π (GroupOn.σ i) = T a 1 i) (β : GroupOn n) :
    skeinAction (M := M) a n (π β) = skeinTranslate a n β := by
  have h : ((skeinAction (M := M) a n).toMonoidHom.comp π).toHomUnits =
      (skeinTranslate a n).toHomUnits := by
    apply GroupOn.hom_ext
    intro i
    ext1
    rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, hπ]
    exact liftBraid_T ..
  have := congrArg (fun φ => (φ β : Module.End R (skeinFunctions (M := M) a n))) h
  simpa using this

/-- The linear map on the Hecke algebra defined by a function on the braid group that satisfies
the skein relation: the value at the trivial braid of the function moved by the action. -/
noncomputable def skeinDescent (f : skeinFunctions (M := M) a n) :
    CatLib.HeckeAlgebra R a 1 n →ₗ[R] M where
  toFun u := (skeinAction a n u f).1 1
  map_add' u v := by simp
  map_smul' r u := by simp

/-- On the image of a braid the linear map of a function is the value of the function. -/
theorem skeinDescent_apply_of_map_σ (π : GroupOn n →* CatLib.HeckeAlgebra R a 1 n)
    (hπ : ∀ i, π (GroupOn.σ i) = T a 1 i) (f : skeinFunctions (M := M) a n)
    (β : GroupOn n) : skeinDescent a n f (π β) = f.1 β := by
  simp [skeinDescent, skeinAction_apply_of_map_σ a n π hπ, skeinTranslate_apply]

/-- Let `π` be a monoid homomorphism from the braid group to the Hecke algebra with quadratic
relation `T² = a T + 1` that sends the Artin generators to the generators.  A function `h` on
the braid group that satisfies the skein relation `h (x σᵢ y) - h (x σᵢ⁻¹ y) = a • h (x y)`
factors through `π` by a unique linear map on the Hecke algebra. -/
theorem exists_unique_skein_descent (π : GroupOn n →* CatLib.HeckeAlgebra R a 1 n)
    (hπ : ∀ i, π (GroupOn.σ i) = T a 1 i) (h : GroupOn n → M)
    (hs : ∀ (x y : GroupOn n) (i : Fin (n - 1)),
      h (x * GroupOn.σ i * y) - h (x * (GroupOn.σ i)⁻¹ * y) = a • h (x * y)) :
    ∃! hbar : CatLib.HeckeAlgebra R a 1 n →ₗ[R] M, ∀ β, hbar (π β) = h β :=
  ⟨skeinDescent a n ⟨h, hs⟩, skeinDescent_apply_of_map_σ a n π hπ ⟨h, hs⟩,
    fun g hg => linearMap_ext_of_map_σ a n π hπ fun β => by
      rw [hg β, skeinDescent_apply_of_map_σ a n π hπ]⟩

end CatLib.HeckeAlgebra

namespace CatLib.HeckeAlgebra

section BraidHom

variable {R : Type*} [CommRing R] (a b : R) [Invertible b] {n : ℕ}

/-- The canonical homomorphism sends each Artin generator to the generator with the same
index. -/
theorem braid_σ (i : Fin (n - 1)) : braid a b n (GroupOn.σ i) = T a b i :=
  braid_generator a b i

/-- The inverse Artin generator acts by the inverse of the quadratic unit. -/
theorem braid_generator_inv (i : Fin (n - 1)) :
    braid a b n (generator n i)⁻¹ = ⅟b • (T a b i - a • (1 : HeckeAlgebra R a b n)) := by
  rw [braid, MonoidHom.comp_apply, map_inv, lift_generator]
  rfl

/-- Adding a trivial strand to a braid agrees with the Hecke tower inclusion. -/
theorem incl_braid (β : GroupOn n) :
    incl a b (Nat.le_succ n) (braid a b n β) =
      braid a b (n + 1) (GroupOn.inclSucc n β) := by
  have h : ((incl a b (Nat.le_succ n)).toMonoidHom.comp (braid a b n)).toHomUnits =
      ((braid a b (n + 1)).comp (GroupOn.inclSucc n)).toHomUnits := by
    apply GroupOn.hom_ext
    intro i
    apply Units.ext
    change incl a b (Nat.le_succ n) (braid a b n (GroupOn.σ i)) =
      braid a b (n + 1) (GroupOn.inclSucc n (GroupOn.σ i))
    rw [GroupOn.inclSucc_σ, braid_σ, braid_σ, incl_T]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h β)

end BraidHom

end CatLib.HeckeAlgebra

namespace CatLib.HeckeAlgebra

section Trace

variable {R : Type*} [CommRing R] (a : R) (n : ℕ) {M : Type*} [AddCommMonoid M] [Module R M]

/-- A linear map on the Hecke algebra that takes the same value on the images of `α * β` and of
`β * α`, for all braids `α` and `β`, is a trace. -/
theorem map_mul_comm_of_map_σ (π : GroupOn n →* CatLib.HeckeAlgebra R a 1 n)
    (hπ : ∀ i, π (GroupOn.σ i) = T a 1 i) (t : CatLib.HeckeAlgebra R a 1 n →ₗ[R] M)
    (h : ∀ α β : GroupOn n, t (π (α * β)) = t (π (β * α))) (x y : CatLib.HeckeAlgebra R a 1 n) :
    t (x * y) = t (y * x) := by
  have hB : ∀ (β : GroupOn n) (x : CatLib.HeckeAlgebra R a 1 n), t (x * π β) = t (π β * x) := by
    intro β x
    have e : t ∘ₗ LinearMap.mulRight R (π β) = t ∘ₗ LinearMap.mulLeft R (π β) :=
      linearMap_ext_of_map_σ a n π hπ fun α => by
        show t (π α * π β) = t (π β * π α)
        rw [← map_mul, ← map_mul, h]
    exact congrArg (fun f : CatLib.HeckeAlgebra R a 1 n →ₗ[R] M => f x) e
  have e : t ∘ₗ LinearMap.mulLeft R x = t ∘ₗ LinearMap.mulRight R x :=
    linearMap_ext_of_map_σ a n π hπ fun β => hB β x
  exact congrArg (fun f : CatLib.HeckeAlgebra R a 1 n →ₗ[R] M => f y) e

end Trace

end CatLib.HeckeAlgebra
