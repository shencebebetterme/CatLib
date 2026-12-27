/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R715.
-/
module

public import CatLib.RingTheory.SplitReduced
public import CatLib.RingTheory.Frobenius.Trace

/-! # Primitive idempotents of a commutative Frobenius algebra -/

@[expose] public section
namespace Frobenius
variable {k C : Type*} [Field k] [CommRing C] [Algebra k C]

/-- The primitive idempotents, ordered by absorption under multiplication. -/
abbrev Points (C : Type*) [CommRing C] :=
  {e : C // IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ g, IsIdempotentElem g → g * e = g → g = 0 ∨ g = e}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- An idempotent of a power of a field is primitive exactly when it is a unit vector. -/
theorem primitive_pi_iff {f : ι → k} :
    (IsIdempotentElem f ∧ f ≠ 0 ∧ ∀ g, IsIdempotentElem g → g * f = g → g = 0 ∨ g = f) ↔
      ∃ i, f = Pi.single i 1 := by
  constructor
  · rintro ⟨hf, hne, hmin⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hfi : f i = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.1 (congrFun hf i)).resolve_left (by simpa using hi)
    refine ⟨i, ((hmin (Pi.single i 1) ?_ ?_).resolve_left ?_).symm⟩
    · funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · funext j
      by_cases hj : j = i
      · subst hj; simp [hfi]
      · simp [hj]
    · exact Pi.single_ne_zero_iff.2 one_ne_zero
  · rintro ⟨i, rfl⟩
    refine ⟨?_, Pi.single_ne_zero_iff.2 one_ne_zero, fun g hg hgi => ?_⟩
    · funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hj : ∀ j, j ≠ i → g j = 0 := fun j hj => by
      simpa [hj] using (congrFun hgi j).symm
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (congrFun hg i) with h | h
    · left
      funext j
      by_cases hji : j = i
      · subst hji; exact h
      · exact hj j hji
    · right
      funext j
      by_cases hji : j = i
      · subst hji; simpa using h
      · simp [hj j hji, hji]

omit [Fintype ι] in
theorem point_iff (φ : C ≃ₐ[k] (ι → k)) {e : C} :
    (IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ g, IsIdempotentElem g → g * e = g → g = 0 ∨ g = e) ↔
      ∃ i, e = φ.symm (Pi.single i 1) := by
  constructor
  · rintro ⟨he,h0,h⟩
    have h' : ∀ g, IsIdempotentElem g → g * φ e = g → g = 0 ∨ g = φ e := by
      intro g hg hge
      have hge' : φ.symm g * e = φ.symm g := φ.injective (by simpa using hge)
      rcases h _ (hg.map φ.symm) hge' with hz|hz
      · left; simpa using congrArg φ hz
      · right; simpa using congrArg φ hz
    obtain ⟨i,hf⟩ := primitive_pi_iff.mp ⟨he.map φ, by simpa using h0, h'⟩
    exact ⟨i, φ.injective (by simpa using hf)⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨he,h0,h⟩ := (primitive_pi_iff (f := Pi.single i (1 : k))).mpr ⟨i,rfl⟩
    refine ⟨he.map φ.symm, by simp, fun g hg hge => ?_⟩
    rcases h _ (hg.map φ) (by simpa using congrArg φ hge) with h'|h'
    · left; simpa using h'
    · right; exact φ.injective (by simpa using h')

omit [Fintype ι] in
/-- The primitive idempotents correspond to the coordinates. -/
theorem exists_pointsEquiv (φ : C ≃ₐ[k] (ι → k)) :
    ∃ p : ι ≃ Points C, ∀ i, (p i : C) = φ.symm (Pi.single i 1) :=
  ⟨Equiv.ofBijective (fun i => ⟨_, (point_iff φ).2 ⟨i, rfl⟩⟩)
    ⟨fun i j hij => by
      have h := congrFun (φ.symm.injective (congrArg Subtype.val hij)) i
      by_contra hne
      simp [hne] at h,
    fun e => ((point_iff φ).1 e.2).imp fun i hi => Subtype.ext hi.symm⟩,
    fun _ => rfl⟩


open scoped Classical in
/-- The intrinsic decomposition, indexed by primitive idempotents. -/
theorem exists_points_product (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [CommRing C] [Algebra k C] [FiniteDimensional k C] [IsSemisimpleRing C] :
    Finite (Points C) ∧ ∃ φ : C ≃ₐ[k] (Points C → k),
      ∀ x, φ.symm (Pi.single x 1) = x.val := by
  obtain ⟨n,⟨e⟩⟩ := CatLib.split_reduced_algebra k C
  obtain ⟨p,hp⟩ := exists_pointsEquiv e
  refine ⟨Finite.of_equiv (Fin n) p, e.trans (AlgEquiv.piCongrLeft' k (fun _ => k) p), fun x => ?_⟩
  obtain ⟨i,rfl⟩ := p.surjective x
  rw [hp i]
  refine congrArg e.symm (funext fun j => ?_)
  simp [AlgEquiv.piCongrLeft'_symm_apply, Pi.single_apply]

omit [Fintype ι] in
theorem mul_symm_single (φ : C ≃ₐ[k] (ι → k)) (c : C) (i : ι) :
    c * φ.symm (Pi.single i 1) = φ c i • φ.symm (Pi.single i 1) := by
  apply φ.injective
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [Fintype ι] in
/-- If the form `(c, c') ↦ θ (c * c')` is nondegenerate, the weights of the unit vectors are
nonzero. -/
theorem weight_ne_zero (φ : C ≃ₐ[k] (ι → k)) {θ : C →ₗ[k] k}
    (hθ : ∀ c, (∀ c', θ (c * c') = 0) → c = 0) (i : ι) : θ (φ.symm (Pi.single i 1)) ≠ 0 := by
  intro h
  have h0 := hθ (φ.symm (Pi.single i 1)) fun c' => by rw [mul_comm, mul_symm_single, map_smul, h,
    smul_zero]
  exact Pi.single_ne_zero_iff.2 (one_ne_zero (α := k)) (φ.symm.injective (h0.trans (map_zero _).symm))

end Frobenius
