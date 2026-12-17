/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:11:31 +08:00
-/
module

public import Lib.ClassField.LocalDuality.RealPlaceSymbols

/-!
# Local unramified unit cocycles

A class represented by an unramified cocycle of local units vanishes.
This is the finite-support step in the cyclotomic splitting theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicSplitting

open scoped Pointwise
open DiscreteUnits DiscreteModule IsLocalGalois Subgroup QZChar

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
  [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
  [L : IsLocalGalois Γ k A]

include L

lemma ord_invariant (g : Γ) (x : DiscreteUnits Ω) :
    ordRat k A (unitsRep g x) = ordRat k A x := by
  rw [← sub_eq_zero, ← map_sub, L.ordRat_eq_zero]
  simp [decompGroup.val_smul (L.mem_decompGroup g), map_div₀]

lemma inertia_normal (g i : Γ) (hi : i ∈ inertiaGroup Γ A) :
    g⁻¹ * i * g ∈ inertiaGroup Γ A := by
  change IsFrob A 1 i at hi
  change IsFrob A 1 _
  have hg : g⁻¹ • A = A := L.mem_decompGroup g⁻¹
  simpa only [hg, inv_inv] using hi.conj g⁻¹

/-- A cochain whose coboundary vanishes whenever one argument is inertia
has integral valuation. Hilbert 90 on inertia normalizes its restriction. -/
lemma integral_cochain (b : Γ → DiscreteUnits Ω) (cb : Continuous b)
    (left : ∀ i ∈ inertiaGroup Γ A, ∀ g, b (i*g) = b i + unitsRep i (b g))
    (right : ∀ g, ∀ i ∈ inertiaGroup Γ A, b (g*i) = b g + unitsRep g (b i))
    (g : Γ) : ∃ n : ℤ, ordRat k A (b g) = n := by
  let I := inertiaGroup Γ A
  let f : Z1 (@unitsRep I Ω _ _ _) :=
    ⟨fun i => b i, cb.comp continuous_subtype_val, fun i j => left i i.2 j⟩
  obtain ⟨m, hm⟩ := hilbert90_unitsRep f
  have hx (i : Γ) (hi : i ∈ I) : b i = unitsRep i m - m := hm ⟨i, hi⟩
  have hfix (i : Γ) (hi : i ∈ I) :
      unitsRep i (b g - (unitsRep g m - m)) = b g - (unitsRep g m - m) := by
    let j := g⁻¹ * i * g
    have hj : j ∈ I := inertia_normal g i hi
    have e : g*j = i*g := by unfold j; group
    have h := right g j hj
    rw [e, left i hi g, hx i hi, hx j hj, map_sub, ← Module.End.mul_apply, ← map_mul,
      e, map_mul, Module.End.mul_apply] at h
    rw [map_sub, map_sub]
    calc
      _ = (unitsRep i m - m + unitsRep i (b g)) -
          unitsRep i (unitsRep g m) + m := by abel
      _ = _ := by rw [h]; abel
  obtain ⟨n, hn⟩ := L.exists_ordRat_eq_intCast hfix
  exact ⟨n, by simpa only [map_sub, ord_invariant, sub_self, sub_zero] using hn⟩

/-- The valuation of a cobounding cochain recovers the rational
representative of the character. -/
lemma valuation_cochain (b : Γ → DiscreteUnits Ω) (cb : Continuous b) (χ : QZChar Γ)
    (e : ∀ g h, ((χ.1 g).carry (χ.1 h) : ℚ) =
      ordRat k A (b h) - ordRat k A (b (g*h)) + ordRat k A (b g))
    (g : Γ) : ordRat k A (b g) = (χ.1 g).fracRep := by
  let d (s : Γ) := ordRat k A (b s) - (χ.1 s).fracRep
  have mul (s t : Γ) : d (s*t) = d s + d t := by
    have h := e s t
    rw [QZ.cast_carry] at h
    have hm : χ.1 (s*t) = χ.1 s + χ.1 t := χ.2.2 s t
    unfold d
    rw [hm]
    linarith
  have one : d 1 = 0 := by
    have h := mul 1 1
    rw [one_mul] at h
    linarith
  have power (n : ℕ) : d (g^n) = n * d g := by
    induction n with
    | zero => simp [one]
    | succ n ih => rw [pow_succ, mul, ih, Nat.cast_succ, add_mul, one_mul]
  -- A continuous homomorphism to discrete ℚ with compact domain vanishes.
  -- Concretely, a common open kernel forces a nonzero multiple of d g to vanish.
  have cp : Continuous (fun p : Γ × Γ => (b p.1, χ.1 p.1)) :=
    (cb.comp continuous_fst).prodMk (χ.2.1.comp continuous_fst)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_apply_eq cp
  have hv := hU _ (U.1.1.pow_index_mem g) 1
  have he : d (g^U.1.1.index) = 0 := by
    change (b _, χ.1 _) = (b 1, χ.1 1) at hv
    unfold d
    rw [show b (g^U.1.1.index) = b 1 from congrArg Prod.fst hv,
      show χ.1 (g^U.1.1.index) = χ.1 1 from congrArg Prod.snd hv]
    exact one
  rw [power] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by simp))

omit L in
private lemma carry_zero (x : QZ) : QZ.carry 0 x = 0 ∧ QZ.carry x 0 = 0 := by
  have hf : QZ.fracRep 0 = 0 := by simpa using QZ.fracRep_mk 0
  constructor <;> apply Int.cast_injective (α := ℚ) <;> simp [QZ.cast_carry, hf]

omit L in
private lemma rearrange {M : Type} [AddCommGroup M] {x y z u : M} (v : M)
    (h : x - y + z = u) : y - v = z - v + (x - u) := by
  rw [← h]
  abel

/-- A continuous cocycle of local units pulled back from the unramified
quotient has zero class. It suffices to test a single inertia argument. -/
lemma local_unramified (a : Z2 (@unitsRep Γ Ω _ _ _))
    (unit : ∀ g h, A (a.1 (g,h)).toMul = 1)
    (left : ∀ i ∈ inertiaGroup Γ A, ∀ g, a.1 (i,g) = a.1 (1,g))
    (right : ∀ g, ∀ i ∈ inertiaGroup Γ A, a.1 (g,i) = a.1 (g,1)) :
    ⟦a⟧ = (0 : H2 (@unitsRep Γ Ω _ _ _)) := by
  -- Choose the unramified character taking the local invariant r on Frobenius.
  -- Its cup product with a uniformizer represents the class of a.
  obtain ⟨r, hr⟩ := L.classOfInv_bijective.surjective ⟦a⟧
  obtain ⟨φ, hφ⟩ := L.frobenius_spec.1
  obtain ⟨χ, ⟨unr, hχ⟩, -⟩ := existsUnique_unramified_char hφ r
  obtain ⟨π, hπ⟩ := L.exists_isUniformiser
  let w := DiscreteUnits.ofBase Γ Ω (Additive.ofMul π)
  have hw : ordRat k A w.1 = 1 := hπ.ordRat_eq_one L
  have e : cyclicClass _ χ w = ⟦a⟧ := by
    rw [L.isClassOfInv_classOfInv.2 χ unr φ hφ w 1 (by simpa using hw),
      one_zsmul, hχ, hr]
  -- The difference of these two representatives is the coboundary of b.
  -- Taking the valuation discards a, whose entries are units.
  obtain ⟨b, cb, he⟩ := QuotientAddGroup.eq_iff_sub_mem.mp e
  change ∀ g h, (χ.1 g).carry (χ.1 h) • w.1 - a.1 (g,h) =
    unitsRep g (b h) - b (g*h) + b g at he
  have hb (g : Γ) : ordRat k A (b g) = (χ.1 g).fracRep := by
    apply valuation_cochain b cb χ _ g
    intro s t
    have hv := congrArg (ordRat k A) (he s t)
    simpa only [map_sub, map_add, map_zsmul, hw, zsmul_eq_mul, mul_one,
      L.ordRat_eq_zero.mpr (unit s t), sub_zero, ord_invariant] using hv
  have hl (i : Γ) (hi : i ∈ inertiaGroup Γ A) (g : Γ) :
      unitsRep i (b g) - b (i*g) + b i = b 1 := by
    rw [← he, left i hi, unr i hi, (carry_zero _).1, zero_smul]
    have h := he 1 g
    have c1 := unr 1 (inertiaGroup Γ A).one_mem
    simpa only [c1, (carry_zero (χ.1 g)).1, zero_smul, map_one,
      Module.End.one_apply, one_mul, sub_self, zero_add] using h
  have ht (g i : Γ) (hi : i ∈ inertiaGroup Γ A) :
      unitsRep g (b i) - b (g*i) + b g = unitsRep g (b 1) := by
    rw [← he, right g i hi, unr i hi, (carry_zero _).2, zero_smul]
    have c1 := unr 1 (inertiaGroup Γ A).one_mem
    simpa only [c1, (carry_zero (χ.1 g)).2, zero_smul, mul_one, sub_add_cancel] using he g 1
  -- Normalize at the identity so Hilbert 90 can be applied on inertia.
  let c (g : Γ) := b g - b 1
  have cl (i : Γ) (hi : i ∈ inertiaGroup Γ A) (g : Γ) :
      c (i*g) = c i + unitsRep i (c g) := by
    have h0 : unitsRep i (b 1) = b 1 := by
      simpa only [mul_one, sub_add_cancel] using hl i hi 1
    unfold c
    rw [map_sub, h0]
    exact rearrange _ (hl i hi g)
  have cr (g i : Γ) (hi : i ∈ inertiaGroup Γ A) :
      c (g*i) = c g + unitsRep g (c i) := by
    unfold c
    rw [map_sub]
    exact rearrange _ (ht g i hi)
  obtain ⟨n, hn⟩ := integral_cochain c (cb.sub continuous_const) cl cr φ
  have hf : QZ.fracRep 0 = 0 := by simpa using QZ.fracRep_mk 0
  have c1 := unr 1 (inertiaGroup Γ A).one_mem
  unfold c at hn
  rw [map_sub, hb, hb, c1, hf, sub_zero, hχ] at hn
  -- The valuation at Frobenius is integral. Its class in ℚ/ℤ is r.
  have rz : r = 0 := by
    rw [← QZ.mk_fracRep r, hn]
    change (↑(n : ℚ) : AddCircle (1 : ℚ)) = 0
    simp
  rw [← hr, rz, map_zero]

end CatLib.CyclotomicSplitting
