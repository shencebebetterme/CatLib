/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/NegligibleGenerated, TemperleyLieb/Negligible/Proofs.
-/
module

public import CatLib.TemperleyLieb.RootOfUnity
public import CatLib.CategoryTheory.Semisimple.FullSchur

@[expose] public section

namespace CatLib.TemperleyLieb

open CategoryTheory Polynomial

universe u

section Span

variable (k : Type u) [CommRing k] (δ : k)

/-- The two-sided ideal of the Temperley–Lieb algebra on `n` strands spanned by its negligible
elements is the ideal of the negligible elements: these form a two-sided ideal already. -/
theorem span_setOf_isNegligible (n : ℕ) :
    TwoSidedIdeal.span {x : TL k δ n |
      IsNegligible k δ x.asHom} = negligibleIdeal k δ n := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [TwoSidedIdeal.mem_span_iff] at hx
    exact hx _ fun y hy => (TwoSidedIdeal.mem_mk' {x : TL k δ n | IsNegligible k δ
      x.asHom} _ _ _ _ _ y).mpr hy
  · exact TwoSidedIdeal.subset_span ((TwoSidedIdeal.mem_mk' {x : TL k δ n | IsNegligible k δ
      x.asHom} _ _ _ _ _ x).mp hx)

/-- An element of the Temperley–Lieb algebra on `n` strands lies in the two-sided ideal spanned
by the negligible elements exactly when it is negligible. -/
theorem mem_span_setOf_isNegligible_iff (n : ℕ) (x : TL k δ n) :
    x ∈ TwoSidedIdeal.span {y : TL k δ n |
        IsNegligible k δ y.asHom} ↔
      IsNegligible k δ x.asHom := by
  rw [span_setOf_isNegligible]
  exact TwoSidedIdeal.mem_mk' {x : TL k δ n | IsNegligible k δ
    x.asHom} _ _ _ _ _ x

end Span

section SemisimpleQuotient

variable {K : Type u} [Field K] {δ : K}

/-- Jones–Wenzl elements on different numbers of strands are orthogonal for composition: any
morphism between them is annihilated. -/
theorem jonesWenzl_comp_comp_eq_zero (s : ℕ)
    (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0) {i j : ℕ} (hi : i < s) (hj : j < s)
    (hij : i ≠ j) (fi : TLCat.obj K δ i ⟶ TLCat.obj K δ i) (hfi : fi = (jonesWenzl K δ i).asHom)
    (fj : TLCat.obj K δ j ⟶ TLCat.obj K δ j) (hfj : fj = (jonesWenzl K δ j).asHom)
    (x : TLCat.obj K δ i ⟶ TLCat.obj K δ j) : fi ≫ x ≫ fj = 0 := by
  have hunit : ∀ l, l < s → 2 ≤ l → IsUnit δ := fun l hl h2 => by
    have h := hΔ 1 (by omega)
    rw [Nat.cast_one, Chebyshev.S_one, eval_X] at h
    exact h.isUnit
  have hu : ∀ l, l < s → ∀ i : ℕ, i < l → IsUnit ((Chebyshev.S K i).eval δ) :=
    fun l hl i hi => (hΔ i (hi.trans hl)).isUnit
  have hkl : ∀ l, l < s → ∀ (a : ℕ) (h : a + 1 < l),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : K)) (jonesWenzl K δ l).asHom = 0 := by
    intro l hl a h
    have := jonesWenzl_mul_gen (hu l hl) a h
    rw [TL.gen_eq, TL.basis_apply] at this
    exact congrArg End.asHom this
  have hkr : ∀ l, l < s → ∀ (a : ℕ) (h : a + 1 < l),
      compose δ (jonesWenzl K δ l).asHom (Finsupp.single (Diagram.cupCap a h) (1 : K)) = 0 := by
    intro l hl a h
    have := gen_mul_jonesWenzl (hu l hl) a h
    rw [TL.gen_eq, TL.basis_apply] at this
    exact congrArg End.asHom this
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have h0 : x ≫ fj = 0 := by
      rw [hfj]
      exact compose_eq_zero_of_lt (hunit j hj) h (jonesWenzl K δ j).asHom (hkl j hj) x
    rw [h0, Limits.comp_zero]
  · have h0 : fi ≫ x = 0 := by
      rw [hfi]
      exact compose_eq_zero_of_lt' (hunit i hi) h (jonesWenzl K δ i).asHom (hkr i hi) x
    rw [← Category.assoc, h0, Limits.zero_comp]

/-- A Jones–Wenzl element composed on both sides of an endomorphism gives a multiple of the
Jones–Wenzl element. -/
theorem exists_jonesWenzl_comp_comp_eq_smul {i : ℕ}
    (hΔ : ∀ l : ℕ, l < i → (Chebyshev.S K l).eval δ ≠ 0)
    (fi : TLCat.obj K δ i ⟶ TLCat.obj K δ i) (hfi : fi = (jonesWenzl K δ i).asHom)
    (x : TLCat.obj K δ i ⟶ TLCat.obj K δ i) : ∃ c : K, fi ≫ x ≫ fi = c • fi := by
  have hu : ∀ l : ℕ, l < i → IsUnit ((Chebyshev.S K l).eval δ) := fun l hl => (hΔ l hl).isUnit
  refine ⟨TL.eps K δ i (End.of x), ?_⟩
  have h1 : x ≫ fi = TL.eps K δ i (End.of x) • fi := by
    rw [hfi]
    exact congrArg End.asHom (jonesWenzl_mul hu (End.of x))
  have h2 : fi ≫ fi = fi := by
    rw [hfi]
    exact congrArg End.asHom (jonesWenzl_mul_self hu)
  rw [h1, Linear.comp_smul, h2]

/-- **Resolution of the identity modulo negligible morphisms.** If the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s` vanishes, then the identity of every
object of the Temperley–Lieb category differs by a negligible morphism from a finite sum of
morphisms that factor through Jones–Wenzl elements on fewer than `s` strands. -/
theorem exists_resolution_modulo_negligible (s : ℕ)
    (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0) (hs : (Chebyshev.S K s).eval δ = 0)
    (f : ∀ j : ℕ, TLCat.obj K δ j ⟶ TLCat.obj K δ j) (hf : ∀ j, f j = (jonesWenzl K δ j).asHom)
    (n : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (j : T → Fin s) (u : ∀ t, TLCat.obj K δ n ⟶ TLCat.obj K δ (j t))
      (v : ∀ t, TLCat.obj K δ (j t) ⟶ TLCat.obj K δ n),
      IsNegligible K δ (𝟙 (TLCat.obj K δ n) - ∑ t, u t ≫ f (j t) ≫ v t) := by
  obtain rfl : f = fun j => (jonesWenzl K δ j).asHom := funext hf
  have h := id_mem_span_of_wenzl
    (fun a b => negligibleSubmodule K δ (TLCat.obj K δ a) (TLCat.obj K δ b))
    (fun _ y hx => IsNegligible.comp_right hx y) (fun x _ hy => IsNegligible.comp_left hy x)
    (fun _ hx => isNegligible_strandRight hx) (fun j => (jonesWenzl K δ j).asHom)
    (fun j : ℕ => (Chebyshev.S K j).eval δ * Ring.inverse ((Chebyshev.S K (j + 1)).eval δ))
    rfl rfl (fun _ => rfl) s n (fun _ => isNegligible_jonesWenzl s hΔ hs _ rfl)
  obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨T, hT, j, u, v, hj, rfl⟩ := ThroughIdempotents.exists_sum_of_mem_closure hx
  refine ⟨T, hT, fun t => ⟨j t, (hj t).2⟩, u, v, ?_⟩
  have hy' : IsNegligible K δ y := hy
  rw [← hxy, add_sub_cancel_left]
  exact hy'

/-- A ring whose quotient by the kernel of a surjective ring homomorphism to a semisimple ring is
taken: the quotient by any two-sided ideal equal to that kernel is semisimple. -/
theorem isSemisimpleRing_quotient_of_ker_eq {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (I : Ideal R) [I.IsTwoSided] (hI : RingHom.ker φ = I)
    [IsSemisimpleRing S] : IsSemisimpleRing (R ⧸ I) := by
  subst hI
  exact (RingHom.quotientKerEquivOfSurjective hφ).symm.isSemisimpleRing

section Functor

open CategoryTheory.Semisimple

variable {D : Type*} [Category D] [Preadditive D] [Linear K D] (G : TLCat K δ ⥤ D)

include G in
/-- **The Schur family of a quotient by the negligible morphisms.** Let `G` be a full linear
functor from the Temperley–Lieb category whose kernel is the negligible morphisms and such that
every object of the target is a retract of an object in the image. If the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s` vanishes, then any splittings `S i`
of the images of the Jones–Wenzl elements on `i < s` strands form a Hom-orthogonal family of
nonzero objects with scalar endomorphisms, and every object of the target is a finite direct sum
of members of the family. -/
theorem schur_of_negligible_kernel [G.Full] [G.Additive]
    (hsmul : ∀ {a b : TLCat K δ} (c : K) (x : a ⟶ b), G.map (c • x) = c • G.map x)
    (hker : ∀ {a b : TLCat K δ} (x : a ⟶ b), G.map x = 0 ↔ IsNegligible K δ x)
    (hret : ∀ Y : D, ∃ (Z : TLCat K δ) (i : Y ⟶ G.obj Z) (r : G.obj Z ⟶ Y), i ≫ r = 𝟙 Y)
    (s : ℕ) (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0)
    (hs : (Chebyshev.S K s).eval δ = 0)
    (f : ∀ j : ℕ, TLCat.obj K δ j ⟶ TLCat.obj K δ j) (hf : ∀ j, f j = (jonesWenzl K δ j).asHom)
    (S : Fin s → D) (ι : ∀ i : Fin s, S i ⟶ G.obj (TLCat.obj K δ i))
    (ρ : ∀ i : Fin s, G.obj (TLCat.obj K δ i) ⟶ S i) (hιρ : ∀ i, ι i ≫ ρ i = 𝟙 (S i))
    (hρι : ∀ i : Fin s, ρ i ≫ ι i = G.map (f i)) :
    HomOrthogonal S ∧ (∀ i (g : S i ⟶ S i), ∃ a : K, g = a • 𝟙 (S i)) ∧ (∀ i, 𝟙 (S i) ≠ 0) ∧
      (∀ Z : TLCat K δ, Nonempty (Decomposition S (G.obj Z))) ∧
      ∀ Y : D, Nonempty (Decomposition S Y) := by
  refine schur_of_full G (fun i : Fin s => TLCat.obj K δ i) (fun i => f i) ι ρ hιρ hρι ?_ ?_ ?_ ?_
    hret
  · intro i j hij x
    rw [jonesWenzl_comp_comp_eq_zero s hΔ i.2 j.2 (fun h => hij (Fin.ext h)) (f i) (hf i) (f j)
      (hf j) x, G.map_zero]
  · intro i x
    obtain ⟨a, ha⟩ := exists_jonesWenzl_comp_comp_eq_smul (fun l hl => hΔ l (hl.trans i.2)) (f i)
      (hf i) x
    exact ⟨a, by rw [ha, hsmul]⟩
  · intro i h
    have hneg : IsNegligible K δ (f i) := (hker _).mp h
    have h1 := (isNegligible_iff (f i)).mp hneg (𝟙 _)
    erw [Category.id_comp, hf] at h1
    exact markovTrace_jonesWenzl_ne_zero i (fun l hl => hΔ l (lt_of_le_of_lt hl i.2)) h1
  · intro Z
    obtain ⟨T, hT, j, u, v, h⟩ := exists_resolution_modulo_negligible s hΔ hs f hf Z
    refine ⟨T, hT, j, u, v, ?_⟩
    have h0 := (hker _).mpr h
    rw [G.map_sub, sub_eq_zero, G.map_sum] at h0
    exact h0

omit [Linear K D] in
/-- The ring of endomorphisms of the image of the object `n` under a full additive functor from
the Temperley–Lieb category whose kernel is the negligible morphisms is the quotient of the
Temperley–Lieb algebra on `n` strands by its negligible ideal; so the latter is semisimple when
the former is. -/
theorem isSemisimpleRing_quotient_negligibleIdeal [G.Full] [G.Additive]
    (hker : ∀ {a b : TLCat K δ} (x : a ⟶ b), G.map x = 0 ↔ IsNegligible K δ x) (n : ℕ)
    [IsSemisimpleRing (End (G.obj (TLCat.obj K δ n)))] :
    IsSemisimpleRing (TL K δ n ⧸ (negligibleIdeal K δ n).asIdeal) := by
  let φ : TL K δ n →+* End (G.obj (TLCat.obj K δ n)) :=
    { G.mapEnd (X := TLCat.obj K δ n) with
      map_zero' := End.ext (G.map_zero _ _)
      map_add' := fun _ _ => End.ext G.map_add }
  refine isSemisimpleRing_quotient_of_ker_eq φ (fun y => ?_) _ ?_
  · obtain ⟨x, hx⟩ := G.map_surjective y.asHom
    exact ⟨End.of x, End.ext hx⟩
  ext x
  rw [RingHom.mem_ker, TwoSidedIdeal.mem_asIdeal]
  change End.of (G.map x.asHom) = 0 ↔ _
  rw [show (End.of (G.map x.asHom) = 0) ↔ G.map x.asHom = 0 from
    ⟨fun h => congrArg End.asHom h, fun h => End.ext h⟩, hker]
  exact (TwoSidedIdeal.mem_mk' {x : TL K δ n | IsNegligible K δ
    x.asHom} _ _ _ _ _ x).symm

end Functor

section Negligible

open CategoryTheory.Semisimple

variable (K δ)

/-- **Semisimplicity of the quotient by the negligible morphisms.** If the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s` vanishes, then the quotients of the
Temperley–Lieb algebras by their negligible ideals are semisimple rings, the Karoubi envelope of
the quotient of the Temperley–Lieb category by the negligible morphisms is a semisimple category,
and its simple objects are, up to isomorphism and without repetition, the images of the
Jones–Wenzl idempotents on fewer than `s` strands. -/
theorem semisimple_karoubi_quotient_negligible (s : ℕ)
    (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0) (hs : (Chebyshev.S K s).eval δ = 0) :
    (∀ n : ℕ, IsSemisimpleRing (TL K δ n ⧸ (negligibleIdeal K δ n).asIdeal)) ∧
      CatLib.HasSimpleBiproducts (Idempotents.Karoubi (Quotient (negligibleRel K δ))) ∧
      (∀ i : Fin s, Simple (((Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel K δ))).obj
        (jwKaroubi K δ i))) ∧
      (∀ i j : Fin s, Nonempty
        (((Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel K δ))).obj
            (jwKaroubi K δ i) ≅
          ((Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel K δ))).obj
            (jwKaroubi K δ j)) → i = j) ∧
      ∀ Y : Idempotents.Karoubi (Quotient (negligibleRel K δ)), Simple Y →
        ∃ i : Fin s, Nonempty
          (Y ≅ ((Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel K δ))).obj
            (jwKaroubi K δ i)) := by
  have hidem : ∀ i : Fin s, jonesWenzl K δ i * jonesWenzl K δ i = jonesWenzl K δ i :=
    fun i => jonesWenzl_mul_self fun l hl => (hΔ l (hl.trans i.2)).isUnit
  let P : Fin s → Idempotents.Karoubi (Quotient (negligibleRel K δ)) := fun i =>
    ⟨⟨TLCat.obj K δ i⟩, (Quotient.functor (negligibleRel K δ)).map
      (jonesWenzl K δ i).asHom,
      (Functor.map_comp _ _ _).symm.trans
        (congrArg (fun e : TLCat.obj K δ i ⟶ TLCat.obj K δ i =>
          (Quotient.functor (negligibleRel K δ)).map e) (congrArg End.asHom (hidem i)))⟩
  have hS : (fun i : Fin s => ((Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel K δ))).obj
      (jwKaroubi K δ i)) = P :=
    funext fun i => functorExtension₂_obj_jwKaroubi_of_isUnit fun l hl =>
      (hΔ l (hl.trans i.2)).isUnit
  have hker : ∀ {a b : TLCat K δ} (x : a ⟶ b),
      (Quotient.functor (negligibleRel K δ) ⋙ Idempotents.toKaroubi _).map x = 0 ↔
        IsNegligible K δ x := by
    intro a b x
    constructor
    · intro h
      have h1 : (Quotient.functor (negligibleRel K δ)).map x =
          (Quotient.functor (negligibleRel K δ)).map 0 := by
        rw [Functor.map_zero]
        exact congrArg Idempotents.Karoubi.Hom.f h
      have h2 : IsNegligible K δ (x - 0) := (Quotient.functor_map_eq_iff _ _ _).mp h1
      rwa [sub_zero] at h2
    · intro h
      have h2 : negligibleRel K δ x 0 := by
        show IsNegligible K δ (x - 0)
        rwa [sub_zero]
      have h1 : (Quotient.functor (negligibleRel K δ)).map x =
          (Quotient.functor (negligibleRel K δ)).map 0 :=
        CategoryTheory.Quotient.sound _ h2
      rw [Functor.comp_map, h1, Functor.map_zero, Functor.map_zero]
  obtain ⟨o, hsc, hne, hZ, hdec⟩ := schur_of_negligible_kernel
    (Quotient.functor (negligibleRel K δ) ⋙ Idempotents.toKaroubi _)
    (fun c x => Idempotents.Karoubi.hom_ext _ _ rfl) hker
    (fun Y => ⟨Y.X.as, Idempotents.Karoubi.decompId_i Y, Idempotents.Karoubi.decompId_p Y,
      (Idempotents.Karoubi.decompId Y).symm⟩) s hΔ hs (fun j => (jonesWenzl K δ j).asHom) (fun _ => rfl)
    P (fun i => Idempotents.Karoubi.decompId_i (P i))
    (fun i => Idempotents.Karoubi.decompId_p (P i))
    (fun i => (Idempotents.Karoubi.decompId (P i)).symm)
    (fun i => (Idempotents.Karoubi.decomp_p (P i)).symm)
  obtain ⟨hss, hsimple, hinj, hsurj⟩ := isSemisimple_of_forall_decomposition o hsc hne hdec
  rw [← hS] at hsimple hinj hsurj
  refine ⟨fun n => ?_, hss, hsimple, hinj, hsurj⟩
  · obtain ⟨E⟩ := hZ (TLCat.obj K δ n)
    have := E.isSemisimpleRing_end o hsc hne
    exact isSemisimpleRing_quotient_negligibleIdeal _ hker n

end Negligible

end SemisimpleQuotient

/-- The Chebyshev value `Δ (m - 1)` vanishes at the loop value `2 cos (π / m)`. -/
theorem eval_S_two_mul_cos_pi_div_eq_zero (m : ℕ) (hm : 2 ≤ m) :
    (Chebyshev.S ℂ ((m - 1 : ℕ) : ℤ)).eval ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) = 0 := by
  rw [← Chebyshev.complex_ofReal_eval_S]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have key := Chebyshev.S_two_mul_real_cos (Real.pi / m) ((m - 1 : ℕ) : ℤ)
  have e : (((m - 1 : ℕ) : ℤ) + 1 : ℝ) * (Real.pi / m) = Real.pi := by
    have h1 : (((m - 1 : ℕ) : ℤ) + 1 : ℝ) = m := by
      have h2 : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
      exact_mod_cast h2
    rw [h1]
    field_simp
  rw [e, Real.sin_pi] at key
  have hsin : 0 < Real.sin (Real.pi / m) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hm0]
      have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [Real.pi_pos]
  rcases mul_eq_zero.mp key with h | h
  · rw [h]
    rfl
  · exact absurd h hsin.ne'

/-- Route: the quotient is governed by the Jones–Wenzl elements `f_j`, `j ≤ m - 2`. The
quantum integers are the Chebyshev values, `[j + 1] = S_j (q + q⁻¹)` (`eval_S_eq_quantumInteger`). At
`δ = 2 cos (π / m)` the Chebyshev values `Δ_j = S_j (δ)` are not zero for `j ≤ m - 2` and
`Δ_(m-1) = 0` (`ChebyshevValues.eval_S_complex_ne_zero`, `eval_S_two_mul_cos_pi_div_eq_zero`),
so `f_0, …, f_(m-1)` exist and are unique (`isJonesWenzlIdempotent_jonesWenzl`,
`IsInternalClasp.eq`) and `f_(m-1)` is negligible (`isNegligible_jonesWenzl`). The negligible
morphisms form the tensor ideal `negligibleTensorIdeal`. Wenzl's
recursion resolves every identity, modulo negligible morphisms, into a finite sum of morphisms
`u ≫ f_j ≫ v` with `j ≤ m - 2` (`exists_resolution_modulo_negligible`, from
`id_mem_span_of_wenzl` and the closure of the negligible morphisms under adding a strand). The
`f_j` are orthogonal for composition, `f_j ≫ x ≫ f_j` is a multiple of `f_j`, and `f_j` has
nonzero trace, so it is not negligible. Hence for the full functor from the Temperley–Lieb
category to the Karoubi envelope of its quotient, whose kernel is the negligible morphisms, the
images of the `f_j` split into a Hom-orthogonal family of nonzero objects with scalar
endomorphisms, and every object is a finite direct sum of them
(`schur_of_negligible_kernel`, from `CategoryTheory.Semisimple.schur_of_full`). Such a family
consists of the simple objects of a semisimple category
(`CategoryTheory.Semisimple.isSemisimple_of_forall_decomposition`), and the endomorphism ring
of the image of the object `n`, which is the quotient of the Temperley–Lieb algebra by its
negligible ideal, is a finite product of matrix rings
(`CategoryTheory.Semisimple.Decomposition.isSemisimpleRing_end`,
`isSemisimpleRing_quotient_negligibleIdeal`); this ideal is the two-sided ideal spanned by the
negligible elements (`span_setOf_isNegligible`). The assembly is
`semisimple_karoubi_quotient_negligible`. -/
theorem semisimple_quotient_by_negligible (m : ℕ) (hm : 2 ≤ m) (δ : ℂ)
    (hδ : δ = ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ)) :
    (∃ I : TensorIdeal ℂ δ,
      ∀ (a b : TLCat ℂ δ) (x : a ⟶ b), x ∈ I.hom a b ↔ IsNegligible ℂ δ x) ∧
    (∀ q : ℂˣ, (q : ℂ) + (q : ℂ)⁻¹ = δ →
      ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → quantumInteger ℂ q (j : ℤ) ≠ (0 : ℂ)) ∧
    (∀ j : ℕ, j ≤ m - 1 → ∃! f : TL ℂ δ j, IsJonesWenzlIdempotent f) ∧
    (∀ n : ℕ,
      (∀ x : TL ℂ δ n,
        x ∈ TwoSidedIdeal.span {y : TL ℂ δ n | IsNegligible ℂ δ y.asHom} ↔
          IsNegligible ℂ δ x.asHom) ∧
      IsSemisimpleRing (TL ℂ δ n ⧸
        (TwoSidedIdeal.span {y : TL ℂ δ n | IsNegligible ℂ δ y.asHom}).asIdeal)) ∧
    CatLib.HasSimpleBiproducts (Idempotents.Karoubi (Quotient (negligibleRel ℂ δ))) ∧
    (∀ j : ℕ, j ≤ m - 2 →
      Simple (((Idempotents.functorExtension₂ _ _).obj
        (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ j))) ∧
    (∀ i j : ℕ, i ≤ m - 2 → j ≤ m - 2 →
      Nonempty (((Idempotents.functorExtension₂ _ _).obj
          (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ i) ≅
        ((Idempotents.functorExtension₂ _ _).obj
          (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ j)) → i = j) ∧
    (∀ S : Idempotents.Karoubi (Quotient (negligibleRel ℂ δ)), Simple S →
      ∃ j : ℕ, j ≤ m - 2 ∧ Nonempty (S ≅ ((Idempotents.functorExtension₂ _ _).obj
        (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ j))) := by
  subst hδ
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    semisimple_karoubi_quotient_negligible ℂ _ (m - 1)
      (fun l hl => ChebyshevValues.eval_S_complex_ne_zero m l (by omega))
      (eval_S_two_mul_cos_pi_div_eq_zero m hm)
  refine ⟨⟨negligibleTensorIdeal ℂ _, fun a b x => mem_negligibleTensorIdeal x⟩,
    fun q hq j hj1 hj2 => ?_, fun j hj => ?_,
    fun n => ⟨mem_span_setOf_isNegligible_iff ℂ _ n, ?_⟩, h2,
    fun j hj => h3 ⟨j, by omega⟩, fun i j hi hj h => ?_, fun S hS => ?_⟩
  · have h8 := ChebyshevValues.eval_S_complex_ne_zero m (j - 1) (by omega)
    have hne : (q : ℂ) ≠ (q : ℂ)⁻¹ := by
      intro he
      have hzero := eval_S_two_mul_cos_pi_div_eq_zero m hm
      rw [← hq, QuantumInteger.eval_S_eq_sum (mul_inv_cancel₀ q.ne_zero), ← he] at hzero
      have hconstant : ∀ i ∈ Finset.range (m - 1 + 1),
          (q : ℂ) ^ i * (q : ℂ) ^ (m - 1 - i) = (q : ℂ) ^ (m - 1) := by
        intro i hi
        rw [← pow_add, Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)]
      rw [Finset.sum_congr rfl hconstant, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hzero
      exact (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ q.ne_zero)) hzero
    have h9 := eval_S_eq_quantumInteger q hne (j - 1)
    have hj : ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) := by omega
    rw [hq, hj] at h9
    rwa [← h9]
  · exact existsUnique_isJonesWenzlIdempotent m hm j (by omega)
  · have h := h1 n
    rw [← span_setOf_isNegligible] at h
    exact h
  · exact congrArg Fin.val (h4 ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  · obtain ⟨i, hi⟩ := h5 S hS
    exact ⟨i, by omega, hi⟩

end CatLib.TemperleyLieb
