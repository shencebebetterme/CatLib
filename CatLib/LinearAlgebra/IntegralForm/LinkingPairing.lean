/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:05:37 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Presentation
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # The torsion linking pairing of a symmetric integral presentation

If `A w = k y` with `k ≠ 0`, the pairing of the classes of `x` and `y`
is `-(x · w) / k` modulo the integers. This convention is the one used for
surgery presentations. The integral form may be singular.
-/

@[expose] public section
namespace Matrix

open scoped Matrix

variable {ι H : Type*} [Fintype ι] [AddCommGroup H] {A : Matrix ι ι ℤ}
    {φ : (ι → ℤ) →+ H}

/-- The signed formula for the torsion pairing of an integral presentation. -/
def PresentsLinkingPairing (A : Matrix ι ι ℤ) (φ : (ι → ℤ) →+ H)
    (l : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)) : Prop :=
  ∀ (a b : AddCommGroup.torsion H) (x y w : ι → ℤ) (k : ℤ),
    φ x = a → φ y = b → k ≠ 0 → A *ᵥ w = k • y →
      l a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ))

theorem Presents.exists_lift (h : A.Presents φ) (a : AddCommGroup.torsion H) :
    ∃ (x v : ι → ℤ) (c : ℤ), φ x = a ∧ c ≠ 0 ∧ A *ᵥ v = c • x := by
  obtain ⟨x, hx⟩ := h.surjective a
  obtain ⟨c, hc, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp a.property
  obtain ⟨v, hv⟩ := (h.ker (c • x)).mp (by rw [map_zsmul, hx, he])
  exact ⟨x, v, c, hx, hc, hv⟩

private def linkValue (x w : ι → ℤ) (k : ℤ) : AddCircle (1 : ℚ) :=
  ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ))

private theorem swap_value (ha : A.IsSymm) {x y u v : ι → ℤ} {c k : ℤ}
    (hc : c ≠ 0) (hk : k ≠ 0) (hu : A *ᵥ u = c • x) (hv : A *ᵥ v = k • y) :
    linkValue x v k = linkValue y u c := by
  have h : c * (x ⬝ᵥ v) = k * (y ⬝ᵥ u) := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hu, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, ha.eq, hv, smul_dotProduct, smul_eq_mul]
  unfold linkValue
  congr 1
  rw [div_eq_div_iff (Int.cast_ne_zero.mpr hk) (Int.cast_ne_zero.mpr hc),
    neg_mul, neg_mul, mul_comm _ (c : ℚ), mul_comm _ (k : ℚ)]
  exact_mod_cast congrArg Neg.neg h

private theorem replace_lift (ha : A.IsSymm) (h : A.Presents φ) {x x' y w : ι → ℤ}
    {k : ℤ} (he : φ x = φ x') (hk : k ≠ 0) (hw : A *ᵥ w = k • y) :
    linkValue x w k = linkValue x' w k := by
  obtain ⟨u, hu⟩ := (h.ker (x - x')).mp (by rw [map_sub, he, sub_self])
  have hd : x ⬝ᵥ w - x' ⬝ᵥ w = k * (y ⬝ᵥ u) := by
    rw [← sub_dotProduct, ← hu, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ha.eq,
      hw, smul_dotProduct, smul_eq_mul]
  unfold linkValue
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-(y ⬝ᵥ u), ?_⟩
  rw [zsmul_one, ← sub_div, ← neg_sub', ← Int.cast_sub, hd, Int.cast_mul,
    Int.cast_neg, neg_div, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hk)]

variable {l : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)}

/-- The formula is symmetric because both multiples can be evaluated on the
same integral bilinear form. -/
theorem PresentsLinkingPairing.symm (hl : A.PresentsLinkingPairing φ l)
    (ha : A.IsSymm) (h : A.Presents φ) (a b : AddCommGroup.torsion H) :
    l a b = l b a := by
  obtain ⟨x, u, c, hx, hc, hu⟩ := h.exists_lift a
  obtain ⟨y, v, k, hy, hk, hv⟩ := h.exists_lift b
  rw [hl _ _ x y v k hx hy hk hv, hl _ _ y x u c hy hx hc hu]
  exact swap_value ha hc hk hu hv

/-- Every symmetric integral presentation induces a unique biadditive linking pairing. -/
theorem Presents.existsUnique_linkingPairing (h : A.Presents φ) (ha : A.IsSymm) :
    ∃! l, A.PresentsLinkingPairing φ l := by
  choose x v k hx hk hv using h.exists_lift
  let f (a b : AddCommGroup.torsion H) := linkValue (x a) (v b) (k b)
  have hs (a b) : f a b = f b a := swap_value ha (hk a) (hk b) (hv a) (hv b)
  have hadd (a b c) : f (a+b) c = f a c + f b c := by
    have he : φ (x (a+b)) = φ (x a + x b) := by rw [map_add, hx, hx, hx]; rfl
    dsimp only [f]
    rw [replace_lift ha h he (hk c) (hv c)]
    simp [linkValue, add_dotProduct, add_div, add_comm]
  have hadd' (a b c) : f a (b+c) = f a b + f a c := by
    rw [hs a, hadd, hs b a, hs c a]
  let L := AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (f a) (hadd' a))
    (fun a b => AddMonoidHom.ext (hadd a b))
  refine ⟨L, ?_, ?_⟩
  · intro a b u y w m hu hy hm hw
    change linkValue (x a) (v b) (k b) = linkValue u w m
    rw [swap_value ha (hk a) (hk b) (hv a) (hv b),
      replace_lift ha h ((hx b).trans hy.symm) (hk a) (hv a),
      swap_value ha hm (hk a) hw (hv a),
      replace_lift ha h ((hx a).trans hu.symm) hm hw]
  · intro M hM
    ext a b
    exact hM a b _ _ _ _ (hx a) (hx b) (hk b) (hv b)

/-- Split off the radical. The remaining matrix presents the torsion group
and its inverse, with a minus sign, gives all values of the linking pairing. -/
theorem PresentsLinkingPairing.decompose [DecidableEq ι] (hl : A.PresentsLinkingPairing φ l)
    (ha : A.IsSymm) (h : A.Presents φ) :
    ∃ (r : ℕ) (B : Matrix (Fin r) (Fin r) ℤ), B.IsSymm ∧ B.det ≠ 0 ∧
      Congruent A (fromBlocks B 0 0
        (0 : Matrix (Fin (Module.finrank ℤ H)) (Fin (Module.finrank ℤ H)) ℤ)) ∧
      ∃ e : B.integralCokernel ≃+ AddCommGroup.torsion H, ∀ y z : Fin r → ℤ,
        l (e (Submodule.Quotient.mk y)) (e (Submodule.Quotient.mk z)) =
          ((-dualPairing B y z : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨r, k, B, hB, hb, hc⟩ := exists_congruent_fromBlocks_zero ha
  obtain ⟨hk, e, he⟩ :=
    h.exists_torsion_equiv hb hc
  subst k
  refine ⟨r, B, hB, hb, hc, e, fun y z => ?_⟩
  obtain ⟨x, u, w, hx, hu, hw, hw'⟩ := he y z
  rw [hl _ _ x u w _ hx hu hb hw, ← hw', neg_div]

/-- Integrality of the inverse pairing with every lattice vector detects
the relation lattice. -/
theorem mem_range_of_dualPairing_integral [DecidableEq ι]
    (ha : A.IsSymm) (hd : A.det ≠ 0) (x : ι → ℤ)
    (h : ∀ y, ∃ m : ℤ, (m : ℚ) = dualPairing A x y) :
    x ∈ LinearMap.range A.mulVecLin := by
  let z := (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratCastVec x
  have hz (i : ι) : ∃ n : ℤ, (n : ℚ) = z i := by
    obtain ⟨n, hn⟩ := h (Pi.single i 1)
    refine ⟨n, hn.trans ?_⟩
    rw [dualPairing_comm ha, dualPairing]
    change ratCastVec (Pi.single i 1) ⬝ᵥ z = z i
    simp [ratCastVec, dotProduct, Pi.single_apply]
  choose w hw using hz
  refine mem_range_mulVecLin.mpr ⟨w, ?_⟩
  have hw' : ratCastVec w = z := funext hw
  have he : ratCastVec (A *ᵥ w) = ratCastVec x := by
    rw [ratCastVec_mulVec, hw']
    dsimp only [z]
    rw [mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_map_intCast_rat hd), one_mulVec]
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun he i)

/-- The torsion linking pairing has trivial radical even if the matrix is singular. -/
theorem PresentsLinkingPairing.nondegenerate (hl : A.PresentsLinkingPairing φ l)
    (ha : A.IsSymm) (h : A.Presents φ) (a : AddCommGroup.torsion H)
    (hz : ∀ b, l a b = 0) : a = 0 := by
  classical
  obtain ⟨_, B, hB, hb, _, e, he⟩ := hl.decompose ha h
  obtain ⟨x, rfl⟩ := e.surjective a
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
    apply mem_range_of_dualPairing_integral hB hb
    intro y
    have hz' := hz (e (Submodule.Quotient.mk y))
    rw [he, AddCircle.coe_neg, neg_eq_zero, AddCircle.coe_eq_zero_iff] at hz'
    simpa only [zsmul_one] using hz'

end Matrix
