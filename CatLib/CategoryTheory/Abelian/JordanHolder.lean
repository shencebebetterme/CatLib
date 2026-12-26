/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:48:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.Subobject

/-! # Jordan–Hölder for objects of finite length (EGNO 1.5.4)

Cut a composition series by the kernel of a simple quotient. Exactly one
factor is lost. Induction on the second series then compares the two
multisets, without requiring a ground field or projective covers.
-/

@[expose] public section
noncomputable section

namespace CatLib.ObjectCompositionSeries

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}

/-- Transport a series across an isomorphism of its final object.
The earlier stages and all simple factors stay the same. -/
theorem exists_of_iso (s : ObjectCompositionSeries X) (e : X ≅ Y) :
    ∃ t : ObjectCompositionSeries Y, t.factors = s.factors := by
  cases s with
  | zero h => exact ⟨.zero (h.of_iso e.symm), rfl⟩
  | snoc T ex simple prev =>
    let U := ShortComplex.mk (T.f ≫ e.hom) (e.inv ≫ T.g) (by simp)
    let iso : T ≅ U := ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
      (by simp [U]) (by simp [U])
    exact ⟨.snoc U (ShortComplex.shortExact_of_iso iso ex) simple prev, rfl⟩

/-- If the restriction of a quotient map `p` to `T.X₁` is still epi, then
the kernel of `p` maps onto `T.X₃`, with kernel `ker (T.f ≫ p)`. -/
private theorem intersection_exact (T : ShortComplex C) (h : T.ShortExact)
    (i : Y ⟶ T.X₂) (p : T.X₂ ⟶ Z) (z : i ≫ p = 0)
    (ex : (ShortComplex.mk i p z).ShortExact) [Epi (T.f ≫ p)] :
    ∃ (m : kernel (T.f ≫ p) ⟶ Y) (w : m ≫ i ≫ T.g = 0),
      (ShortComplex.mk m (i ≫ T.g) w).ShortExact := by
  have mi : Mono i := ex.mono_f
  have ep : Epi p := ex.epi_g
  have := h.mono_f
  have := h.epi_g
  let a := kernel.ι (T.f ≫ p)
  obtain ⟨m, hm⟩ := ex.exact.lift' (a ≫ T.f) (by simp [a])
  change m ≫ i = a ≫ T.f at hm
  have : Mono m := by
    have : Mono (m ≫ i) := by rw [hm]; unfold a; infer_instance
    exact mono_of_mono m i
  have : Epi (i ≫ T.g) := by
    apply Preadditive.epi_of_cancel_zero
    intro W b hb
    obtain ⟨d, hd⟩ := ex.exact.desc' (T.g ≫ b) (by simpa using hb)
    change p ≫ d = T.g ≫ b at hd
    have zero : d = 0 := (cancel_epi (T.f ≫ p)).1 (by simp [hd])
    exact (cancel_epi T.g).1 (by rw [← hd, zero, comp_zero, comp_zero])
  have w : m ≫ i ≫ T.g = 0 := by rw [← Category.assoc, hm]; simp
  refine ⟨m, w, { exact := ?_ }⟩
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι' m w fun {A} b hb => ?_
  let d := h.exact.lift (b ≫ i) (by simpa using hb)
  have hd : d ≫ T.f = b ≫ i := h.exact.lift_f _ _
  have hd' : d ≫ T.f ≫ p = 0 := by rw [← Category.assoc, hd]; simp [z]
  refine ⟨kernel.lift (T.f ≫ p) d hd', (cancel_mono i).1 ?_⟩
  rw [Category.assoc, hm, ← Category.assoc, kernel.lift_ι, hd]

/-- Removing an arbitrary simple quotient `Z` of `X` removes exactly the
class of `Z` from the factors of any series of `X`. -/
theorem cut (s : ObjectCompositionSeries X) (i : Y ⟶ X) (p : X ⟶ Z) (z : i ≫ p = 0)
    (ex : (ShortComplex.mk i p z).ShortExact) [Simple Z] :
    ∃ t : ObjectCompositionSeries Y, s.factors = SimpleClass.of Z ::ₘ t.factors := by
  have mi : Mono i := ex.mono_f
  have ep : Epi p := ex.epi_g
  induction s generalizing Y with
  | zero h => exact (Simple.not_isZero Z (IsZero.of_epi p h)).elim
  | snoc T h simple prev ih =>
    have := h.mono_f
    have := h.epi_g
    by_cases hz : T.f ≫ p = 0
    · obtain ⟨d, hd⟩ := h.exact.desc' p hz
      have nd : d ≠ 0 := fun he => Simple.not_isZero Z
        (IsZero.of_epi_eq_zero p (by simp [← hd, he]))
      have := isIso_of_hom_simple nd
      obtain ⟨u, hu⟩ := ex.exact.lift' T.f hz
      change u ≫ i = T.f at hu
      obtain ⟨v, hv⟩ := h.exact.lift' i ((cancel_mono d).1 (by simp [hd, z]))
      let e : T.X₁ ≅ Y := ⟨u, v, (cancel_mono T.f).1 (by simp [hv, hu]),
        (cancel_mono i).1 (by simp [hu, hv])⟩
      obtain ⟨t, ht⟩ := prev.exists_of_iso e
      exact ⟨t, by rw [factors, ht, SimpleClass.of_eq_iff.mpr ⟨asIso d⟩]⟩
    · have := epi_of_nonzero_to_simple hz
      obtain ⟨m, w, hw⟩ := intersection_exact T h i p z ex
      obtain ⟨t, ht⟩ := ih (kernel.ι (T.f ≫ p)) (T.f ≫ p) (kernel.condition _)
        { exact := ShortComplex.exact_kernel _ } inferInstance inferInstance
      refine ⟨.snoc (ShortComplex.mk m (i ≫ T.g) w) hw simple t, ?_⟩
      rw [factors, ht]
      exact Multiset.cons_swap _ _ _

/-- EGNO 1.5.4. Any two composition series of an object in an abelian
category have the same multiset of simple isomorphism classes. -/
theorem jordanHolder (s t : ObjectCompositionSeries X) : s.factors = t.factors := by
  induction t with
  | zero h =>
    cases s with
    | zero => rfl
    | snoc T e simple prev =>
      have := e.epi_g
      exact (Simple.not_isZero T.X₃ (IsZero.of_epi T.g h)).elim
  | snoc T h simple prev ih =>
    obtain ⟨u, hu⟩ := s.cut T.f T.g T.zero h
    rw [hu, ih u, factors]


/-- Equal factors under an isomorphism of the terminal objects, without a
finiteness hypothesis on the category. -/
theorem jordanHolder_of_iso (s : ObjectCompositionSeries X)
    (t : ObjectCompositionSeries Y) (e : X ≅ Y) : s.factors = t.factors := by
  obtain ⟨u, hu⟩ := s.exists_of_iso e
  exact hu.symm.trans (u.jordanHolder t)


/-- Restrict a short exact sequence along a subobject of its last term.
The same pullback is the kernel of the composite quotient map. -/
theorem restrict_exact (T : ShortComplex C) (h : T.ShortExact)
    (i : X ⟶ Y) (p : Y ⟶ T.X₂) (z : i ≫ p = 0)
    (ex : (ShortComplex.mk i p z).ShortExact) :
    ∃ (m : X ⟶ pullback p T.f) (w : m ≫ pullback.snd p T.f = 0)
      (w' : pullback.fst p T.f ≫ p ≫ T.g = 0),
      (ShortComplex.mk m (pullback.snd p T.f) w).ShortExact ∧
      (ShortComplex.mk (pullback.fst p T.f) (p ≫ T.g) w').ShortExact := by
  have mi : Mono i := ex.mono_f
  have ep : Epi p := ex.epi_g
  have := h.mono_f
  have := h.epi_g
  let m := pullback.lift i (0 : X ⟶ T.X₁) (by simpa using z : i ≫ p = 0 ≫ T.f)
  have hm : m ≫ pullback.fst p T.f = i := pullback.lift_fst _ _ _
  have : Mono m := mono_of_mono_fac hm
  have w : m ≫ pullback.snd p T.f = 0 := pullback.lift_snd _ _ _
  have w' : pullback.fst p T.f ≫ p ≫ T.g = 0 := by
    rw [← Category.assoc, pullback.condition]; simp
  refine ⟨m, w, w', { exact := ?_ }, { exact := ?_ }⟩
  · apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' m w fun {A} a ha => ?_
    have hz : (a ≫ pullback.fst p T.f) ≫ p = 0 := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ha, zero_comp]
    refine ⟨ex.exact.lift _ hz, (cancel_mono (pullback.fst p T.f)).1 ?_⟩
    rw [Category.assoc, hm]
    exact ex.exact.lift_f _ _
  · apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' _ w' fun {A} a ha => ?_
    have hz : (a ≫ p) ≫ T.g = 0 := by simpa using ha
    exact ⟨pullback.lift a (h.exact.lift _ hz) (h.exact.lift_f _ _).symm, pullback.lift_fst _ _ _⟩

/-- Extend a series of the kernel one simple factor at a time by restricting
the extension along a series of the quotient. -/
theorem _root_.CatLib.HasFiniteLength.extension {i : X ⟶ Y} {p : Y ⟶ Z} {z : i ≫ p = 0}
    (h : (ShortComplex.mk i p z).ShortExact)
    (a : HasFiniteLength X) (c : HasFiniteLength Z) : HasFiniteLength Y := by
  obtain ⟨s⟩ := c
  induction s generalizing Y with
  | zero hz =>
    have : IsIso i := h.isIso_f_iff.mpr hz
    exact ⟨(a.some.exists_of_iso (asIso i)).choose⟩
  | snoc T ex simple prev ih =>
    obtain ⟨m, w, w', left, right⟩ := restrict_exact T ex i p z h
    exact HasFiniteLength.snoc (ih left) right simple

/-- The factors of an extension are the factors of its subobject and
quotient together, with multiplicity, in any abelian category. -/
theorem factors_add {i : X ⟶ Y} {p : Y ⟶ Z} {z : i ≫ p = 0}
    (h : (ShortComplex.mk i p z).ShortExact)
    (a : ObjectCompositionSeries X) (b : ObjectCompositionSeries Y)
    (c : ObjectCompositionSeries Z) : b.factors = a.factors + c.factors := by
  induction c generalizing Y with
  | zero hz =>
    have : IsIso i := h.isIso_f_iff.mpr hz
    rw [factors, add_zero]
    exact b.jordanHolder_of_iso a (asIso i).symm
  | snoc T ex simple prev ih =>
    obtain ⟨m, w, w', left, right⟩ := restrict_exact T ex i p z h
    obtain ⟨u, hu⟩ := b.cut _ _ _ right
    rw [hu, ih left u, factors, Multiset.add_cons]

/-- A nonzero quotient of a finite-length object admits a simple quotient. -/
theorem exists_simple_quotient (s : ObjectCompositionSeries X) (p : X ⟶ Y) [Epi p]
    (nz : ¬ IsZero Y) : ∃ (Z : C) (_ : Simple Z) (q : Y ⟶ Z), Epi q := by
  induction s with
  | zero h => exact (nz (IsZero.of_epi p h)).elim
  | snoc T h simple prev ih =>
    by_cases he : Epi (T.f ≫ p)
    · exact ih (T.f ≫ p)
    have := h.epi_g
    let c := cokernel.π (T.f ≫ p)
    obtain ⟨d, hd⟩ := h.exact.desc' (p ≫ c) (by rw [← Category.assoc]; exact cokernel.condition _)
    have nd : d ≠ 0 := by
      intro hd0
      apply he
      apply Preadditive.epi_of_cokernel_zero
      exact (cancel_epi p).1 (by change p ≫ c = _; simp [← hd, hd0])
    have := mono_of_nonzero_from_simple nd
    have : Epi d := epi_of_epi_fac hd
    have := isIso_of_mono_of_epi d
    exact ⟨T.X₃, simple, c ≫ inv d, inferInstance⟩

/-- A proper subobject of a finite-length object lies inside a maximal
subobject, exhibited as the kernel of a simple quotient. -/
theorem exists_simple_quotient_killing (s : ObjectCompositionSeries X)
    (i : Y ⟶ X) [Mono i] (hi : ¬ IsIso i) :
    ∃ (Z : C) (_ : Simple Z) (q : X ⟶ Z), Epi q ∧ i ≫ q = 0 := by
  have nz : ¬ IsZero (cokernel i) := by
    intro h
    have := Preadditive.epi_of_isZero_cokernel i h
    exact hi (isIso_of_mono_of_epi i)
  obtain ⟨Z, hZ, q, hq⟩ := s.exists_simple_quotient (cokernel.π i) nz
  exact ⟨Z, hZ, cokernel.π i ≫ q, inferInstance, by simp⟩

/-- Membership of the subobject represented by `i` in the chain of stages
of `s`. The final stage is the identity subobject, represented by any iso. -/
inductive Contains : {X Y : C} → ObjectCompositionSeries X → (Y ⟶ X) → Prop
  | top {X Y : C} (s : ObjectCompositionSeries X) (i : Y ⟶ X) [IsIso i] : Contains s i
  | step {Y : C} (T : ShortComplex C) (h : T.ShortExact) (simple : Simple T.X₃)
      {prev : ObjectCompositionSeries T.X₁} {i : Y ⟶ T.X₁} (hi : Contains prev i) :
      Contains (.snoc T h simple prev) (i ≫ T.f)

/-- A series can be chosen to contain all the prescribed nested subobjects.
The inequalities between their representatives are witnessed by factorizations. -/
theorem exists_containing (s : ObjectCompositionSeries X)
    {ι : Type*} [LinearOrder ι] [Fintype ι] {A : ι → C} (m : ∀ i, A i ⟶ X)
    [∀ i, Mono (m i)] (nested : ∀ i j, i ≤ j → ∃ f, f ≫ m j = m i) :
    ∃ t : ObjectCompositionSeries X, ∀ i, t.Contains (m i) := by
  classical
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing X ι with
  | h n ih =>
    let proper := Finset.univ.filter fun i => ¬ IsIso (m i)
    by_cases hp : proper.Nonempty
    · let j := proper.max' hp
      have hj : ¬ IsIso (m j) := (Finset.mem_filter.mp (proper.max'_mem hp)).2
      obtain ⟨Z, hZ, q, hq, hz⟩ := s.exists_simple_quotient_killing (m j) hj
      have ex : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
        { exact := ShortComplex.exact_kernel q }
      obtain ⟨u, hu⟩ := s.cut _ _ _ ex
      have lt : u.length < n := by
        rw [← hn]
        simp [length, hu]
      have kill (i : ↥proper) : m i ≫ q = 0 := by
        obtain ⟨f, hf⟩ := nested i j (proper.le_max' _ i.property)
        rw [← hf, Category.assoc, hz, comp_zero]
      let a (i : ↥proper) := kernel.lift q (m i) (kill i)
      have mon (i : ↥proper) : Mono (a i) :=
        mono_of_mono_fac (kernel.lift_ι q (m i) (kill i))
      have chain (i l : ↥proper) (hil : i ≤ l) : ∃ f, f ≫ a l = a i := by
        obtain ⟨f, hf⟩ := nested i l hil
        exact ⟨f, (cancel_mono (kernel.ι q)).1 (by simp [a, hf])⟩
      obtain ⟨v, hv⟩ := ih _ lt u a chain rfl
      refine ⟨.snoc _ ex hZ v, fun i => ?_⟩
      by_cases hi : IsIso (m i)
      · exact .top _ _
      let l : ↥proper := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have stage := Contains.step _ ex hZ (hv l)
      change Contains _ (a l ≫ kernel.ι q) at stage
      simpa [a, l] using stage
    · refine ⟨s, fun i => ?_⟩
      have : IsIso (m i) := by
        by_contra hi
        exact hp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact .top _ _

end CatLib.ObjectCompositionSeries

namespace CatLib
open CategoryTheory
variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- EGNO 1.5.4. Every finite filtration of a finite-length object refines
to a composition series. Even a chain omitting zero or the top is allowed. -/
theorem HasFiniteLength.exists_refinement (hX : HasFiniteLength X)
    {ι : Type*} [LinearOrder ι] [Finite ι] (F : ι →o Subobject X) :
    ∃ t : ObjectCompositionSeries X, ∀ i, t.Contains (F i).arrow := by
  let := Fintype.ofFinite ι
  exact hX.some.exists_containing (fun i => (F i).arrow) fun i j h =>
    ⟨Subobject.ofLE _ _ (F.monotone h), Subobject.ofLE_arrow _⟩

end CatLib
