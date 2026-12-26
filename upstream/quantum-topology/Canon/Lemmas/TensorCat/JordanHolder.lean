/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Jordan–Hölder theorem for abelian categories.
-/
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

@[expose] public section
/-! # The Jordan–Hölder theorem for abelian categories -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {A : Type w} [AddCommMonoid A]

/-- `CompositionValue φ X a` says that the object `X` is reached from a zero object by
finitely many steps, each passing from a subobject to an object with simple quotient, and
that the values of `φ` on these simple quotients add up to `a`. A step is given by a
monomorphism `i : X ⟶ Y` and a cokernel `p : Y ⟶ Z` of `i` with `Z` simple. So a
derivation of `CompositionValue φ X a` is a Jordan–Hölder series of `X`, weighted by `φ`. -/
inductive CompositionValue (φ : C → A) : C → A → Prop
  | zero (X : C) (h : IsZero X) : CompositionValue φ X 0
  | step {X Y Z : C} {a : A} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0) (hi : Mono i)
      (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (hX : CompositionValue φ X a)
      (hZ : Simple Z) : CompositionValue φ Y (a + φ Z)

variable {φ : C → A}

/-- A weighted Jordan–Hölder series can be moved along an isomorphism. -/
theorem CompositionValue.of_iso {X Y : C} (e : X ≅ Y) {a : A} (h : CompositionValue φ X a) :
    CompositionValue φ Y a := by
  cases h with
  | zero _ hX => exact CompositionValue.zero Y (hX.of_iso e.symm)
  | @step X' _ Z a' i p w hi hp hX hZ =>
    refine CompositionValue.step (i ≫ e.hom) (e.inv ≫ p) (by simp [w]) (mono_comp i e.hom) ?_
      hX hZ
    obtain ⟨hp⟩ := hp
    have hw : ∀ {W : C} (g : Y ⟶ W), (i ≫ e.hom) ≫ g = 0 → i ≫ e.hom ≫ g = 0 := by
      intro W g hg
      simpa using hg
    refine ⟨CokernelCofork.IsColimit.ofπ _ _
      (fun {W} g hg => (CokernelCofork.IsColimit.desc' hp (e.hom ≫ g) (hw g hg)).1) ?_ ?_⟩
    · intro W g hg
      have h1 := (CokernelCofork.IsColimit.desc' hp (e.hom ≫ g) (hw g hg)).2
      simp only [Cofork.π_ofπ] at h1
      rw [Category.assoc, h1]
      simp
    · intro W g hg m hm
      apply Cofork.IsColimit.hom_ext hp
      have h1 := (CokernelCofork.IsColimit.desc' hp (e.hom ≫ g) (hw g hg)).2
      simp only [Cofork.π_ofπ] at h1 ⊢
      rw [h1, ← hm]
      simp

/-- An object with a Jordan–Hölder series has every property of objects that holds for zero
objects and passes from a subobject to the whole object when the quotient is simple. -/
theorem CompositionValue.induction {X : C} {a : A} (h : CompositionValue φ X a) {P : C → Prop}
    (zero : ∀ X : C, IsZero X → P X)
    (step : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y) : P X := by
  induction h with
  | zero X hX => exact zero X hX
  | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ

end ZeroMorphisms

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {A : Type w} [AddCommMonoid A]
  {φ : C → A}

/-- In an abelian category, an epimorphism onto a simple object is a step of a Jordan–Hölder
series: it is the cokernel of its kernel. -/
theorem CompositionValue.of_kernel {X Z : C} (q : X ⟶ Z) [Epi q] (hZ : Simple Z) {a : A}
    (h : CompositionValue φ (kernel q) a) : CompositionValue φ X (a + φ Z) :=
  CompositionValue.step (kernel.ι q) q (kernel.condition q) inferInstance
    ⟨Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι q) (kernel.condition q))
      (kernelIsKernel q)⟩ h hZ

/-- In a step `i : X ⟶ Y`, `p : Y ⟶ Z` of a Jordan–Hölder series in an abelian category,
every morphism to `Y` that `p` kills factors through `i`. -/
theorem exists_fac_of_step {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0) [Mono i]
    (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) {W : C} (f : W ⟶ Y)
    (hf : f ≫ p = 0) : ∃ g : W ⟶ X, g ≫ i = f := by
  obtain ⟨hp⟩ := hp
  have hk := Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ p w) hp
  exact ⟨(KernelFork.IsLimit.lift' hk f hf).1, (KernelFork.IsLimit.lift' hk f hf).2⟩

/-- In a step `i : X ⟶ Y`, `p : Y ⟶ Z` of a Jordan–Hölder series, every morphism from `Y`
that kills `i` factors through `p`. -/
theorem exists_fac_of_step' {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0)
    (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) {W : C} (f : Y ⟶ W)
    (hf : i ≫ f = 0) : ∃ g : Z ⟶ W, p ≫ g = f := by
  obtain ⟨hp⟩ := hp
  exact ⟨(CokernelCofork.IsColimit.desc' hp f hf).1, (CokernelCofork.IsColimit.desc' hp f hf).2⟩

/-- The cokernel of a step of a Jordan–Hölder series is an epimorphism. -/
theorem epi_of_step {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0)
    (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) : Epi p := by
  obtain ⟨hp⟩ := hp
  exact epi_of_isColimit_cofork hp

/-- In an abelian category, an epimorphism `q` is a cokernel of a monomorphism `j` with
`j ≫ q = 0` through which every morphism killed by `q` factors. -/
theorem nonempty_isColimit_of_exists_fac {K X Z : C} (j : K ⟶ X) (q : X ⟶ Z) (w : j ≫ q = 0)
    [Mono j] [Epi q] (h : ∀ {W : C} (k : W ⟶ X), k ≫ q = 0 → ∃ l : W ⟶ K, l ≫ j = k) :
    Nonempty (IsColimit (CokernelCofork.ofπ q w)) :=
  ⟨Abelian.epiIsCokernelOfKernel (KernelFork.ofι j w)
    (KernelFork.IsLimit.ofι' j w fun k hk => ⟨(h k hk).choose, (h k hk).choose_spec⟩)⟩

/-- **Subobjects of objects of finite length.** In an abelian category, a subobject of an
object with a Jordan–Hölder series has a Jordan–Hölder series. -/
theorem CompositionValue.exists_of_mono {X Y : C} {b : A} (h : CompositionValue φ Y b)
    (f : X ⟶ Y) [Mono f] : ∃ a : A, CompositionValue φ X a := by
  induction h generalizing X with
  | zero Y hY => exact ⟨0, CompositionValue.zero X (IsZero.of_mono f hY)⟩
  | @step Y' Y Z b' i p w hi hp _ hZ ih =>
    by_cases hq : f ≫ p = 0
    · -- `X` lies in the subobject `Y'`
      obtain ⟨g, hg⟩ := exists_fac_of_step i p w hp f hq
      have : Mono g := mono_of_mono_fac hg
      exact ih g
    · -- `X` maps onto the simple quotient, with kernel inside `Y'`
      have : Epi (f ≫ p) := epi_of_nonzero_to_simple hq
      obtain ⟨g, hg⟩ := exists_fac_of_step i p w hp (kernel.ι (f ≫ p) ≫ f)
        (by rw [Category.assoc, kernel.condition])
      have : Mono g := mono_of_mono_fac hg
      obtain ⟨a, ha⟩ := ih g
      exact ⟨a + φ Z, CompositionValue.of_kernel (f ≫ p) hZ ha⟩

/-- **Quotients of objects of finite length.** In an abelian category, a quotient of an
object with a Jordan–Hölder series has a Jordan–Hölder series. -/
theorem CompositionValue.exists_of_epi {Y Q : C} {b : A} (h : CompositionValue φ Y b)
    (f : Y ⟶ Q) [Epi f] : ∃ c : A, CompositionValue φ Q c := by
  induction h generalizing Q with
  | zero Y hY => exact ⟨0, CompositionValue.zero Q (IsZero.of_epi f hY)⟩
  | @step Y' Y Z b' i p w hi hp _ hZ ih =>
    -- the image `Q'` of `Y'` in `Q` has a series; the quotient `Q / Q'` is a quotient of `Z`
    obtain ⟨c, hc⟩ := ih (factorThruImage (i ≫ f))
    have hfac : i ≫ f ≫ cokernel.π (image.ι (i ≫ f)) = 0 := by
      calc i ≫ f ≫ cokernel.π (image.ι (i ≫ f))
          = factorThruImage (i ≫ f) ≫ image.ι (i ≫ f) ≫ cokernel.π (image.ι (i ≫ f)) := by
            rw [image.fac_assoc, Category.assoc]
        _ = 0 := by rw [cokernel.condition, comp_zero]
    obtain ⟨θ, hθ⟩ := exists_fac_of_step' i p w hp (f ≫ cokernel.π (image.ι (i ≫ f))) hfac
    have hepi : Epi (p ≫ θ) := by
      rw [hθ]
      infer_instance
    have : Epi θ := epi_of_epi p θ
    by_cases h0 : θ = 0
    · -- `Q' = Q`
      have hz : IsZero (cokernel (image.ι (i ≫ f))) := IsZero.of_epi_eq_zero θ h0
      have : Epi (image.ι (i ≫ f)) :=
        Abelian.epi_of_cokernel_π_eq_zero _ (hz.eq_of_tgt _ _)
      have : IsIso (image.ι (i ≫ f)) := isIso_of_mono_of_epi _
      exact ⟨c, hc.of_iso (asIso (image.ι (i ≫ f)))⟩
    · -- `Q / Q'` is isomorphic to `Z`
      have : Mono θ := mono_of_nonzero_from_simple h0
      have : IsIso θ := isIso_of_mono_of_epi θ
      have hs : Simple (cokernel (image.ι (i ≫ f))) := Simple.of_iso (asIso θ).symm
      exact ⟨c + φ (cokernel (image.ι (i ≫ f))),
        CompositionValue.step (image.ι (i ≫ f)) (cokernel.π _) (cokernel.condition _)
          inferInstance ⟨cokernelIsCokernel _⟩ hc hs⟩

/-- **Extensions of objects of finite length.** In an abelian category, if `f : X ⟶ Y` is a
monomorphism with cokernel `g : Y ⟶ Z` and `X`, `Z` have Jordan–Hölder series of weights
`a`, `c`, then `Y` has a Jordan–Hölder series of weight `a + c`: a series of `X` followed by
the preimages of a series of `Z`. -/
theorem CompositionValue.of_extension {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0)
    [Mono f] (hg : Nonempty (IsColimit (CokernelCofork.ofπ g w))) {a c : A}
    (hX : CompositionValue φ X a) (hZ : CompositionValue φ Z c) :
    CompositionValue φ Y (a + c) := by
  induction hZ generalizing Y with
  | zero Z hZ0 =>
    have : Epi f := Preadditive.epi_of_cancel_zero f (fun h hh => by
      obtain ⟨t, ht⟩ := exists_fac_of_step' f g w hg h hh
      rw [← ht, hZ0.eq_of_src t 0, comp_zero])
    have : IsIso f := isIso_of_mono_of_epi f
    rw [add_zero]
    exact hX.of_iso (asIso f)
  | @step Z' Z T c' j r wr hj hr _ hT ih =>
    have hge : Epi g := epi_of_step f g w hg
    have hre : Epi r := epi_of_step j r wr hr
    -- the preimage `Y'` of `Z'` in `Y` is the kernel of `Y ⟶ Z ⟶ T`
    have hf' : f ≫ g ≫ r = 0 := by rw [← Category.assoc, w, zero_comp]
    obtain ⟨g', hg'⟩ := exists_fac_of_step j r wr hr (kernel.ι (g ≫ r) ≫ g)
      (by rw [Category.assoc, kernel.condition])
    have hfm : Mono (kernel.lift (g ≫ r) f hf') := mono_of_mono_fac (kernel.lift_ι _ f hf')
    have w' : kernel.lift (g ≫ r) f hf' ≫ g' = 0 := by
      rw [← cancel_mono j, Category.assoc, hg', kernel.lift_ι_assoc, w, zero_comp]
    -- `Y'` is the pullback of `Z'` along `g`, so it maps onto `Z'`
    have hlim : IsLimit (PullbackCone.mk g' (kernel.ι (g ≫ r)) hg') :=
      PullbackCone.IsLimit.mk hg'
        (fun t => kernel.lift (g ≫ r) t.snd (by
          rw [← Category.assoc, ← t.condition, Category.assoc, wr, comp_zero]))
        (fun t => by
          rw [← cancel_mono j, Category.assoc, hg', kernel.lift_ι_assoc, t.condition])
        (fun t => kernel.lift_ι _ _ _)
        (fun t m _ hm => by
          rw [← cancel_mono (kernel.ι (g ≫ r)), hm, kernel.lift_ι])
    have hg'e : Epi g' := Abelian.epi_fst_of_isLimit (f := j) (g := g) hlim
    -- and `X` is the kernel of `Y' ⟶ Z'`
    have hcok : Nonempty (IsColimit (CokernelCofork.ofπ g' w')) :=
      nonempty_isColimit_of_exists_fac _ g' w' (fun {W} k hk => by
        obtain ⟨l, hl⟩ := exists_fac_of_step f g w hg (k ≫ kernel.ι (g ≫ r))
          (by rw [Category.assoc, ← hg', ← Category.assoc, hk, zero_comp])
        exact ⟨l, by rw [← cancel_mono (kernel.ι (g ≫ r)), Category.assoc, kernel.lift_ι, hl]⟩)
    have hY' := ih (kernel.lift (g ≫ r) f hf') g' w' hcok
    rw [← add_assoc]
    exact CompositionValue.of_kernel (g ≫ r) hT hY'

/-- A weighted Jordan–Hölder series also records its length: it is a series for the weight
with values in `A × ℕ` that adds `1` in the second component at each step. -/
theorem CompositionValue.exists_length {X : C} {a : A} (h : CompositionValue φ X a) :
    ∃ n : ℕ, CompositionValue (fun Z => (φ Z, (1 : ℕ))) X (a, n) := by
  induction h with
  | zero X hX => exact ⟨0, CompositionValue.zero X hX⟩
  | step i p w hi hp _ hZ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, CompositionValue.step i p w hi hp hn hZ⟩

/-- The Jordan–Hölder theorem, with lengths recorded, by induction on the length of the
first series. -/
theorem CompositionValue.unique_aux
    (hφ : ∀ {S T : C}, Simple S → Simple T → (S ≅ T) → φ S = φ T) (n : ℕ) :
    ∀ {X : C} {v v' : A × ℕ}, CompositionValue (fun Z => (φ Z, (1 : ℕ))) X v → v.2 = n →
      CompositionValue (fun Z => (φ Z, (1 : ℕ))) X v' → v = v' := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro X v v' h1 hn h2
    cases h1 with
    | zero _ hX0 =>
      cases h2 with
      | zero _ _ => rfl
      | @step X₂ _ S₂ v₂ i₂ p₂ w₂ hi₂ hp₂ h2' hS₂ =>
        have : Epi p₂ := epi_of_step i₂ p₂ w₂ hp₂
        exact absurd (IsZero.of_epi p₂ hX0) (Simple.not_isZero S₂)
    | @step X₁ _ S₁ v₁ i₁ p₁ w₁ hi₁ hp₁ h1' hS₁ =>
      have hp₁e : Epi p₁ := epi_of_step i₁ p₁ w₁ hp₁
      cases h2 with
      | zero _ hX0 => exact absurd (IsZero.of_epi p₁ hX0) (Simple.not_isZero S₁)
      | @step X₂ _ S₂ v₂ i₂ p₂ w₂ hi₂ hp₂ h2' hS₂ =>
        have hp₂e : Epi p₂ := epi_of_step i₂ p₂ w₂ hp₂
        have hlen : v₁.2 < n := by
          rw [← hn]
          exact Nat.lt_succ_self _
        by_cases hq : i₁ ≫ p₂ = 0
        · -- the two last steps have the same subobject
          obtain ⟨θ, hθ⟩ := exists_fac_of_step' i₁ p₁ w₁ hp₁ p₂ hq
          have hθe : Epi θ := by
            have : Epi (p₁ ≫ θ) := by rw [hθ]; exact hp₂e
            exact epi_of_epi p₁ θ
          have hθ0 : θ ≠ 0 := fun h0 => Simple.not_isZero S₂ (IsZero.of_epi_eq_zero θ h0)
          have hθi : IsIso θ := isIso_of_hom_simple hθ0
          obtain ⟨e, he⟩ := exists_fac_of_step i₂ p₂ w₂ hp₂ i₁ hq
          have hq' : i₂ ≫ p₁ = 0 := by
            rw [← cancel_mono θ, Category.assoc, hθ, w₂, zero_comp]
          obtain ⟨e', he'⟩ := exists_fac_of_step i₁ p₁ w₁ hp₁ i₂ hq'
          have h12 : e ≫ e' = 𝟙 X₁ := by
            rw [← cancel_mono i₁, Category.assoc, he', he, Category.id_comp]
          have h21 : e' ≫ e = 𝟙 X₂ := by
            rw [← cancel_mono i₂, Category.assoc, he, he', Category.id_comp]
          have hv : v₁ = v₂ := IH v₁.2 hlen h1' rfl (h2'.of_iso ⟨e', e, h21, h12⟩)
          have hψ : φ S₁ = φ S₂ := hφ hS₁ hS₂ (asIso θ)
          rw [hv, hψ]
        · -- the two subobjects differ: compare both with their intersection
          have hqe : Epi (i₁ ≫ p₂) := epi_of_nonzero_to_simple hq
          obtain ⟨u, hu⟩ := h1'.exists_of_mono (kernel.ι (i₁ ≫ p₂))
          have hX₁ := CompositionValue.of_kernel (i₁ ≫ p₂) hS₂ hu
          have hv₁ : v₁ = u + (φ S₂, 1) := IH v₁.2 hlen h1' rfl hX₁
          obtain ⟨j, hj⟩ := exists_fac_of_step i₂ p₂ w₂ hp₂ (kernel.ι (i₁ ≫ p₂) ≫ i₁)
            (by rw [Category.assoc, kernel.condition])
          have hjm : Mono j := mono_of_mono_fac hj
          have hq' : i₂ ≫ p₁ ≠ 0 := by
            intro h0
            obtain ⟨θ, hθ⟩ := exists_fac_of_step' i₂ p₂ w₂ hp₂ p₁ h0
            have hθe : Epi θ := by
              have : Epi (p₂ ≫ θ) := by rw [hθ]; exact hp₁e
              exact epi_of_epi p₂ θ
            have hθ0 : θ ≠ 0 := fun h0 => Simple.not_isZero S₁ (IsZero.of_epi_eq_zero θ h0)
            have hθi : IsIso θ := isIso_of_hom_simple hθ0
            apply hq
            rw [← cancel_mono θ, Category.assoc, hθ, w₁, zero_comp]
          have hq'e : Epi (i₂ ≫ p₁) := epi_of_nonzero_to_simple hq'
          have wj : j ≫ i₂ ≫ p₁ = 0 := by
            rw [← Category.assoc, hj, Category.assoc, w₁, comp_zero]
          have hcok : Nonempty (IsColimit (CokernelCofork.ofπ (i₂ ≫ p₁) wj)) :=
            nonempty_isColimit_of_exists_fac j (i₂ ≫ p₁) wj (fun {W} k hk => by
              obtain ⟨s, hs⟩ := exists_fac_of_step i₁ p₁ w₁ hp₁ (k ≫ i₂)
                (by rw [Category.assoc, hk])
              have hs0 : s ≫ i₁ ≫ p₂ = 0 := by
                rw [← Category.assoc, hs, Category.assoc, w₂, comp_zero]
              refine ⟨kernel.lift (i₁ ≫ p₂) s hs0, ?_⟩
              rw [← cancel_mono i₂, Category.assoc, hj, kernel.lift_ι_assoc, hs])
          have hX₂ := CompositionValue.step (φ := fun Z => (φ Z, (1 : ℕ))) j (i₂ ≫ p₁) wj hjm
            hcok hu hS₁
          have hlen' : (u + (φ S₁, (1 : ℕ))).2 < n := by
            rw [hv₁] at hlen
            exact hlen
          have hv₂ : u + (φ S₁, 1) = v₂ := IH _ hlen' hX₂ rfl h2'
          rw [hv₁, ← hv₂]
          exact add_right_comm u _ _

/-- **The Jordan–Hölder theorem.** In an abelian category, let `φ` be a function on objects
with values in a commutative monoid that takes the same value on isomorphic simple objects.
Then any two Jordan–Hölder series of an object have the same weight: the sum of the values
of `φ` on the simple quotients of a series does not depend on the series. -/
theorem CompositionValue.unique
    (hφ : ∀ {S T : C}, Simple S → Simple T → (S ≅ T) → φ S = φ T) {X : C} {a b : A}
    (h1 : CompositionValue φ X a) (h2 : CompositionValue φ X b) : a = b := by
  obtain ⟨n, hn⟩ := h1.exists_length
  obtain ⟨m, hm⟩ := h2.exists_length
  exact congrArg Prod.fst (CompositionValue.unique_aux hφ n hn rfl hm)

/-- Any two Jordan–Hölder series of an object of an abelian category have the same
length. -/
theorem CompositionValue.length_unique {X : C} {n m : ℕ}
    (h1 : CompositionValue (fun _ : C => (1 : ℕ)) X n)
    (h2 : CompositionValue (fun _ : C => (1 : ℕ)) X m) : n = m :=
  CompositionValue.unique (fun _ _ _ => rfl) h1 h2

/-- The weight of a Jordan–Hölder series is additive on short exact sequences: if the two
ends of a short exact sequence have series of weights `a` and `c`, the middle term has a
series of weight `a + c`. -/
theorem CompositionValue.of_shortExact {S : ShortComplex C} (hS : S.ShortExact) {a c : A}
    (h₁ : CompositionValue φ S.X₁ a) (h₃ : CompositionValue φ S.X₃ c) :
    CompositionValue φ S.X₂ (a + c) :=
  haveI := hS.mono_f
  CompositionValue.of_extension S.f S.g S.zero ⟨hS.gIsCokernel⟩ h₁ h₃

/-- If the middle term of a short exact sequence has a Jordan–Hölder series of weight `b`,
then both ends have Jordan–Hölder series, and their weights add up to `b`. -/
theorem CompositionValue.exists_of_shortExact
    (hφ : ∀ {S T : C}, Simple S → Simple T → (S ≅ T) → φ S = φ T) {S : ShortComplex C}
    (hS : S.ShortExact) {b : A} (h₂ : CompositionValue φ S.X₂ b) :
    ∃ a c : A, CompositionValue φ S.X₁ a ∧ CompositionValue φ S.X₃ c ∧ a + c = b := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨a, ha⟩ := h₂.exists_of_mono S.f
  obtain ⟨c, hc⟩ := h₂.exists_of_epi S.g
  exact ⟨a, c, ha, hc, CompositionValue.unique hφ (CompositionValue.of_shortExact hS ha hc) h₂⟩

/-- An object has a Jordan–Hölder series of length zero exactly when it is a zero object. -/
theorem CompositionValue.length_zero_iff {X : C} :
    CompositionValue (fun _ : C => (1 : ℕ)) X 0 ↔ IsZero X := by
  constructor
  · intro h
    by_contra hX
    cases h with
    | zero _ h0 => exact hX h0
  · intro hX
    exact CompositionValue.zero X hX

/-- In an abelian category, a subobject of an object with a Jordan–Hölder series of length
`b` has a Jordan–Hölder series of length at most `b`, and of length less than `b` unless it
is the whole object. -/
theorem CompositionValue.exists_length_le_of_mono {X Y : C} {b : ℕ}
    (h : CompositionValue (fun _ : C => (1 : ℕ)) Y b) (f : X ⟶ Y) [Mono f] :
    ∃ a : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) X a ∧ a ≤ b ∧ (¬ IsIso f → a < b) := by
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  obtain ⟨a, c, ha, hc, habc⟩ := CompositionValue.exists_of_shortExact (fun _ _ _ => rfl) hS h
  refine ⟨a, ha, by omega, fun hf => ?_⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hz : IsZero (cokernel f) := CompositionValue.length_zero_iff.1 hc
    have : Epi f := Abelian.epi_of_cokernel_π_eq_zero _ (hz.eq_of_tgt _ _)
    exact hf (isIso_of_mono_of_epi f)
  omega

/-- **Finite length implies the chain conditions.** In an abelian category, an object with a
Jordan–Hölder series is Artinian and Noetherian: the length of a subobject grows strictly
with the subobject and is bounded by the length of the object. -/
theorem CompositionValue.isArtinianObject_and_isNoetherianObject {X : C} {n : ℕ}
    (h : CompositionValue (fun _ : C => (1 : ℕ)) X n) :
    IsArtinianObject X ∧ IsNoetherianObject X := by
  have hlen : ∀ B : Subobject X, ∃ b : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) (B : C) b ∧
      b ≤ n := fun B => by
    obtain ⟨b, hb, hbn, -⟩ := h.exists_length_le_of_mono B.arrow
    exact ⟨b, hb, hbn⟩
  choose ℓ hℓ hℓn using hlen
  have hmono : StrictMono ℓ := by
    intro B B' hBB'
    obtain ⟨a, ha, -, hlt⟩ := (hℓ B').exists_length_le_of_mono (Subobject.ofLE B B' hBB'.le)
    rw [CompositionValue.length_unique (hℓ B) ha]
    refine hlt fun hiso => hBB'.ne ?_
    exact Subobject.eq_of_comm (asIso (Subobject.ofLE B B' hBB'.le)) (Subobject.ofLE_arrow _)
  constructor
  · rw [isArtinianObject_iff_not_strictAnti]
    intro f hf
    exact not_strictAnti_of_wellFoundedLT (fun m => ℓ (f m)) (hmono.comp_strictAnti hf)
  · rw [isNoetherianObject_iff_not_strictMono]
    intro f hf
    have h1 : n + 1 ≤ ℓ (f (n + 1)) := (hmono.comp hf).le_apply
    have h2 := hℓn (f (n + 1))
    omega

/-- In an abelian category, the quotient of an object by a maximal proper subobject is
simple. -/
theorem simple_cokernel_of_isCoatom {X : C} (M : Subobject X) (hM : IsCoatom M) :
    Simple (cokernel M.arrow) := by
  have hπ : cokernel.π M.arrow ≠ 0 := by
    intro h0
    have : Epi M.arrow := Abelian.epi_of_cokernel_π_eq_zero _ h0
    have : IsIso M.arrow := isIso_of_mono_of_epi _
    exact hM.1 (Subobject.eq_top_of_isIso_arrow M)
  refine ⟨fun {Y} f _ => ⟨fun hiso hf => hπ ?_, fun hf => ?_⟩⟩
  · have h1 : 𝟙 (cokernel M.arrow) = 0 := by
      rw [← IsIso.inv_hom_id f]
      exact (congrArg (fun t => inv f ≫ t) hf).trans comp_zero
    rw [← Category.comp_id (cokernel.π M.arrow), h1, comp_zero]
  · have hle : M ≤ Subobject.mk (pullback.snd f (cokernel.π M.arrow)) :=
      Subobject.le_mk_of_comm
        (pullback.lift 0 M.arrow (by rw [zero_comp, cokernel.condition]))
        (pullback.lift_snd _ _ _)
    rcases hM.le_iff.1 hle with htop | heq
    · have hiso : IsIso (pullback.snd f (cokernel.π M.arrow)) :=
        (Subobject.isIso_iff_mk_eq_top _).2 htop
      have hfac : (inv (pullback.snd f (cokernel.π M.arrow)) ≫
          pullback.fst f (cokernel.π M.arrow)) ≫ f = cokernel.π M.arrow := by
        rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
      have : Epi f := epi_of_epi_fac hfac
      exact isIso_of_mono_of_epi f
    · exfalso
      have h1 : pullback.snd f (cokernel.π M.arrow) ≫ cokernel.π M.arrow = 0 := by
        rw [← Subobject.ofMkLE_arrow (le_of_eq heq), Category.assoc, cokernel.condition,
          comp_zero]
      have h2 : pullback.fst f (cokernel.π M.arrow) ≫ f = 0 := by
        rw [pullback.condition, h1]
      exact hf ((cancel_epi (pullback.fst f (cokernel.π M.arrow))).1 (by rw [h2, comp_zero]))

/-- **The chain conditions imply finite length.** In an abelian category, an object that is
Artinian and Noetherian has a Jordan–Hölder series: by the ascending chain condition every
nonzero subobject has a maximal proper subobject, with simple quotient, and by the descending
chain condition passing to such subobjects reaches zero in finitely many steps. -/
theorem exists_compositionValue_of_isArtinianObject_of_isNoetherianObject (φ : C → A) (X : C)
    [IsArtinianObject X] [IsNoetherianObject X] : ∃ a : A, CompositionValue φ X a := by
  have key : ∀ B : Subobject X, ∃ a : A, CompositionValue φ (B : C) a := by
    intro B
    induction B using WellFoundedLT.induction with
    | ind B ih =>
      by_cases hB : IsZero (B : C)
      · exact ⟨0, CompositionValue.zero _ hB⟩
      · have : IsNoetherianObject (B : C) := isNoetherianObject_of_mono B.arrow
        have : Nontrivial (Subobject (B : C)) := Subobject.nontrivial_of_not_isZero hB
        have : IsCoatomic (Subobject (B : C)) :=
          inferInstance
        obtain ⟨M, hM, -⟩ :=
          (eq_top_or_exists_le_coatom (⊥ : Subobject (B : C))).resolve_left bot_ne_top
        have hlt : Subobject.mk (M.arrow ≫ B.arrow) < B := by
          refine lt_of_le_of_ne (Subobject.mk_le_of_comm M.arrow rfl) fun heq => hM.1 ?_
          apply Subobject.map_obj_injective B.arrow
          calc (Subobject.map B.arrow).obj M
              = (Subobject.map B.arrow).obj (Subobject.mk M.arrow) := by
                rw [Subobject.mk_arrow]
            _ = Subobject.mk (M.arrow ≫ B.arrow) := Subobject.map_mk _ _
            _ = B := heq
            _ = (Subobject.map B.arrow).obj ⊤ := by rw [Subobject.map_top, Subobject.mk_arrow]
        obtain ⟨a, ha⟩ := ih _ hlt
        exact ⟨a + φ (cokernel M.arrow),
          CompositionValue.step M.arrow (cokernel.π M.arrow) (cokernel.condition _)
            inferInstance ⟨cokernelIsCokernel _⟩
            (ha.of_iso (Subobject.underlyingIso (M.arrow ≫ B.arrow)))
            (simple_cokernel_of_isCoatom M hM)⟩
  obtain ⟨a, ha⟩ := key ⊤
  exact ⟨a, ha.of_iso (asIso (⊤ : Subobject X).arrow)⟩

/-- **Finite length and the chain conditions.** In an abelian category, an object has a
Jordan–Hölder series if and only if it is Artinian and Noetherian, that is, its subobjects
satisfy the descending and the ascending chain condition. -/
theorem exists_compositionValue_iff_isArtinianObject_and_isNoetherianObject (X : C) :
    (∃ n : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) X n) ↔
      IsArtinianObject X ∧ IsNoetherianObject X :=
  ⟨fun ⟨_, h⟩ => h.isArtinianObject_and_isNoetherianObject, fun ⟨_, _⟩ =>
    exists_compositionValue_of_isArtinianObject_of_isNoetherianObject _ X⟩

end Abelian

end TensorCat
