/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/FusionFunctor.
-/
module

public import CatLib.TemperleyLieb.Fusion
public import CatLib.CategoryTheory.Monoidal.LinearQuotient
public import CatLib.TemperleyLieb.MinimalIdeal
public import CatLib.TemperleyLieb.FusionStep
public import CatLib.CategoryTheory.Semisimple.PieriRecursion

@[expose] public section

/-!
# Juxtaposition functors on the semisimple quotient and the fusion rules

Juxtaposition with a fixed object of the idempotent completion of the Temperley–Lieb category,
on either side, is an additive functor that descends to the quotient by the negligible
morphisms. With the fusion step of `CatLib.TemperleyLieb.FusionStep` and the recursion of
`CatLib.CategoryTheory.Semisimple.PieriRecursion` this gives the fusion rules of SU(2) at level `k`.

* `Idempotents.Karoubi.exists_biproduct_of_eq_add`: splitting an idempotent of the idempotent
  completion of a preadditive category into two summands;
* `karoubiTensorRight`, `karoubiTensorLeft`: juxtaposition with a fixed object as functors on the
  idempotent completion; `fusionRight`, `fusionLeft`: the functors they induce on the quotient
  by the negligible morphisms;
* `jwKaroubi_zero`, `jwKaroubi_one`, `karoubiTensor_zero`, `karoubiTensor_karoubiTensor_strand`:
  the objects of zero and one strands, the unit law and associativity with one strand;
* `exists_biproduct_karoubiTensor_strand`, `finrank_hom_fusionRight_strand`: the object of the
  Jones–Wenzl element on `t + 1` strands with a strand added is the direct sum of the objects of
  the Jones–Wenzl elements on `t + 2` and on `t` strands;
* `fusion_rules_of_schur`: the fusion rules, from a Schur family of the objects of the
  Jones–Wenzl elements on at most `k` strands.
-/

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type*} [Category C] [Preadditive C]

/-- Splitting an idempotent of the idempotent completion into two: if an idempotent `J` of `A` is
the sum of an idempotent `f` and a morphism `p` orthogonal to it that factors as `cap ≫ cup`
through an object `B`, with `cup ≫ cap` an idempotent `e` of `B` that `cup` begins with and `cap`
ends with, then the object `(A, J)` of the idempotent completion is the direct sum of `(A, f)`
and `(B, e)`: there are inclusions and projections with the biproduct relations. -/
theorem exists_biproduct_of_eq_add {A B : C} (J f p : A ⟶ A) (e : B ⟶ B) (cup : B ⟶ A)
    (cap : A ⟶ B) (hJ : J = f + p) (hff : f ≫ f = f) (hfp : f ≫ p = 0) (hpf : p ≫ f = 0)
    (h1 : cup ≫ cap = e) (h2 : cap ≫ cup = p) (h3 : e ≫ cup = cup) (h4 : cap ≫ e = cap)
    (hJJ : J ≫ J = J) (hee : e ≫ e = e) :
    ∃ (i₁ : (⟨A, f, hff⟩ : Karoubi C) ⟶ ⟨A, J, hJJ⟩)
      (p₁ : (⟨A, J, hJJ⟩ : Karoubi C) ⟶ ⟨A, f, hff⟩)
      (i₂ : (⟨B, e, hee⟩ : Karoubi C) ⟶ ⟨A, J, hJJ⟩)
      (p₂ : (⟨A, J, hJJ⟩ : Karoubi C) ⟶ ⟨B, e, hee⟩),
      i₁ ≫ p₁ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₁ ≫ p₂ = 0 ∧ i₂ ≫ p₁ = 0 ∧ p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
  have hcp : cup ≫ p = cup := by rw [← h2, ← Category.assoc, h1, h3]
  have hpc : p ≫ cap = cap := by rw [← h2, Category.assoc, h1, h4]
  have hcf : cup ≫ f = 0 := by rw [← hcp, Category.assoc, hpf, Limits.comp_zero]
  have hfc : f ≫ cap = 0 := by rw [← hpc, ← Category.assoc, hfp, Limits.zero_comp]
  have hfJ : f ≫ J = f := by rw [hJ, Preadditive.comp_add, hff, hfp, add_zero]
  have hJf : J ≫ f = f := by rw [hJ, Preadditive.add_comp, hff, hpf, add_zero]
  have hcJ : cup ≫ J = cup := by rw [hJ, Preadditive.comp_add, hcf, hcp, zero_add]
  have hJc : J ≫ cap = cap := by rw [hJ, Preadditive.add_comp, hfc, hpc, zero_add]
  refine ⟨⟨f, by rw [hfJ, hff]⟩, ⟨f, by rw [hff, hJf]⟩, ⟨cup, by rw [hcJ, h3]⟩,
    ⟨cap, by rw [h4, hJc]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hom_ext _ _ hff
  · exact hom_ext _ _ h1
  · exact hom_ext _ _ hfc
  · exact hom_ext _ _ hcf
  · refine hom_ext _ _ ?_
    change f ≫ f + cap ≫ cup = J
    rw [hff, h2, hJ]

end CategoryTheory.Idempotents.Karoubi

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

section Functors

variable {k : Type u} [CommRing k] {δ : k}

/-- The interchange law with the two composites given by equations. -/
theorem tensorHom_comp_tensorHom_of_eq {l m n l' m' n' : ℕ}
    {x : TLCat.obj k δ l ⟶ TLCat.obj k δ m} {y : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    {z : TLCat.obj k δ l ⟶ TLCat.obj k δ n}
    {x' : TLCat.obj k δ l' ⟶ TLCat.obj k δ m'} {y' : TLCat.obj k δ m' ⟶ TLCat.obj k δ n'}
    {z' : TLCat.obj k δ l' ⟶ TLCat.obj k δ n'} (h : x ≫ y = z) (h' : x' ≫ y' = z') :
    tensorHom x x' ≫ tensorHom y y' = tensorHom z z' :=
  (tensorHom_comp_tensorHom x y x' y').trans (congrArg₂ tensorHom h h')

/-- Juxtaposition is the Karoubi tensor product. -/
noncomputable abbrev karoubiTensorRight (R : Idempotents.Karoubi (TLCat k δ)) :=
  MonoidalCategory.tensorRight R

noncomputable abbrev karoubiTensorLeft (R : Idempotents.Karoubi (TLCat k δ)) :=
  MonoidalCategory.tensorLeft R

/-- If the difference of two morphisms is negligible, so is the difference of their
juxtapositions with a morphism on the right. -/
theorem isNegligible_tensorHom_sub_left {m n m' n' : ℕ}
    {x y : TLCat.obj k δ m ⟶ TLCat.obj k δ n} (h : IsNegligible k δ (x - y))
    (u : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    IsNegligible k δ (tensorHom x u - tensorHom y u) := by
  rw [← tensorHom_sub_left]
  exact h.tensorHom_right u

/-- If the difference of two morphisms is negligible, so is the difference of their
juxtapositions with a morphism on the left. -/
theorem isNegligible_tensorHom_sub_right {m n m' n' : ℕ}
    {x y : TLCat.obj k δ m ⟶ TLCat.obj k δ n} (h : IsNegligible k δ (x - y))
    (u : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    IsNegligible k δ (tensorHom u x - tensorHom u y) := by
  rw [← tensorHom_sub_right]
  exact h.tensorHom_left u

/-- Negligible morphisms form a tensor ideal on the idempotent completion. -/
instance karoubiNegligibleRel.tensorStable :
    TensorStable (karoubiNegligibleRel k δ) where
  left R {P P' f g} h :=
    isNegligible_tensorHom_sub_right (m := P.X) (n := P'.X) (m' := R.X) (n' := R.X)
      (x := f.f) (y := g.f) h R.p
  right {P P' f g} R h :=
    isNegligible_tensorHom_sub_left (m := P.X) (n := P'.X) (m' := R.X) (n' := R.X)
      (x := f.f) (y := g.f) h R.p

instance karoubiNegligibleRel.monoidalPreadditive :
    MonoidalPreadditive (Quotient (karoubiNegligibleRel k δ)) :=
  TensorStable.monoidalPreadditive _ (karoubiNegligibleRel.add k δ)

instance karoubiNegligibleRel.monoidalLinear :
    MonoidalLinear k (Quotient (karoubiNegligibleRel k δ)) :=
  TensorStable.monoidalLinear _ k (karoubiNegligibleRel.smul k δ)

instance karoubiNegligibleRel.functor_linear :
    (Quotient.functor (karoubiNegligibleRel k δ)).Linear k where
  map_smul := by intros; rfl

/-- The right and left fusion functors are the usual tensor functors in
the quotient monoidal category. -/
noncomputable abbrev fusionRight (R : Idempotents.Karoubi (TLCat k δ)) :=
  MonoidalCategory.tensorRight ((Quotient.functor (karoubiNegligibleRel k δ)).obj R)

noncomputable abbrev fusionLeft (R : Idempotents.Karoubi (TLCat k δ)) :=
  MonoidalCategory.tensorLeft ((Quotient.functor (karoubiNegligibleRel k δ)).obj R)

/-- The functor `fusionRight R` on the image of a morphism of the idempotent completion. -/
theorem fusionRight_map (R : Idempotents.Karoubi (TLCat k δ))
    {P P' : Idempotents.Karoubi (TLCat k δ)} (f : P ⟶ P') :
    (fusionRight R).map ((Quotient.functor (karoubiNegligibleRel k δ)).map f) =
      (Quotient.functor (karoubiNegligibleRel k δ)).map ((karoubiTensorRight R).map f) :=
  rfl

/-- The functor `fusionLeft R` on the image of a morphism of the idempotent completion. -/
theorem fusionLeft_map (R : Idempotents.Karoubi (TLCat k δ))
    {P P' : Idempotents.Karoubi (TLCat k δ)} (f : P ⟶ P') :
    (fusionLeft R).map ((Quotient.functor (karoubiNegligibleRel k δ)).map f) =
      (Quotient.functor (karoubiNegligibleRel k δ)).map ((karoubiTensorLeft R).map f) :=
  rfl

end Functors

section Objects

variable {k : Type u} [CommRing k] {δ : k}

/-- The unit is a Jones–Wenzl idempotent on fewer than two strands. -/
theorem isJonesWenzlIdempotent_one_of_lt_two {a : ℕ} (ha : a < 2) :
    IsJonesWenzlIdempotent (1 : TL k δ a) :=
  ⟨one_mul 1, by simp, fun i hi => absurd hi (by omega)⟩

/-- The object given by the Jones–Wenzl element on no strand is the object `0`. -/
theorem jwKaroubi_zero :
    jwKaroubi k δ 0 = (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 0) :=
  jwKaroubi_of_isJonesWenzlIdempotent (isJonesWenzlIdempotent_one_of_lt_two Nat.two_pos)

/-- The object given by the Jones–Wenzl element on one strand is the object `1`. -/
theorem jwKaroubi_one :
    jwKaroubi k δ 1 = (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1) :=
  jwKaroubi_of_isJonesWenzlIdempotent (isJonesWenzlIdempotent_one_of_lt_two Nat.one_lt_two)

/-- Juxtaposition with the object `0` on the right does nothing. -/
theorem karoubiTensor_zero (P : Idempotents.Karoubi (TLCat k δ)) :
    karoubiTensor P ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 0)) = P := by
  have h : (karoubiTensor P ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 0))).p =
      P.p :=
    tensorLin_id_zero (m := P.X) (n := P.X) P.p
  exact Idempotents.Karoubi.ext rfl
    ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

/-- The object `0` with the object `1` on its right is the object `1`. -/
theorem karoubiTensor_zero_one :
    karoubiTensor ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 0))
        ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)) =
      (Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1) := by
  have h : (karoubiTensor ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 0))
      ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1))).p =
      ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)).p :=
    tensorHom_id_id (k := k) (δ := δ) 0 1
  exact Idempotents.Karoubi.ext rfl
    ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

/-- Juxtaposition of objects of the idempotent completion is associative when the last object
is one strand. -/
theorem karoubiTensor_karoubiTensor_strand (R P : Idempotents.Karoubi (TLCat k δ)) :
    karoubiTensor (karoubiTensor R P)
        ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)) =
      karoubiTensor R
        (karoubiTensor P ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1))) := by
  have h : (karoubiTensor (karoubiTensor R P)
        ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1))).p =
      (karoubiTensor R
        (karoubiTensor P ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)))).p :=
    tensorLin_tensorLin_one (m := R.X) (n := R.X) (m' := P.X) (n' := P.X) R.p P.p
      (Finsupp.single (Diagram.id 1) 1)
  exact Idempotents.Karoubi.ext rfl
    ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

/-- **The fusion step in the idempotent completion.** When the Chebyshev values
`Δ 0, …, Δ (t + 1)` are units, the object given by the Jones–Wenzl element on `t + 1` strands
with a strand added is the direct sum of the objects given by the Jones–Wenzl elements on
`t + 2` and on `t` strands: there are inclusions `i₁`, `i₂` and projections `p₁`, `p₂` with the
biproduct relations. -/
theorem exists_biproduct_karoubiTensor_strand (t : ℕ)
    (hΔ : ∀ j : ℕ, j < t + 2 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    ∃ (i₁ : jwKaroubi k δ (t + 2) ⟶ karoubiTensor (jwKaroubi k δ (t + 1))
          ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)))
      (p₁ : karoubiTensor (jwKaroubi k δ (t + 1))
          ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)) ⟶ jwKaroubi k δ (t + 2))
      (i₂ : jwKaroubi k δ t ⟶ karoubiTensor (jwKaroubi k δ (t + 1))
          ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)))
      (p₂ : karoubiTensor (jwKaroubi k δ (t + 1))
          ((Idempotents.toKaroubi (TLCat k δ)).obj (TLCat.obj k δ 1)) ⟶ jwKaroubi k δ t),
      i₁ ≫ p₁ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₁ ≫ p₂ = 0 ∧ i₂ ≫ p₁ = 0 ∧ p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
  have hΔ1 : ∀ j : ℕ, j < t + 1 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ) :=
    fun j hj => hΔ j (by omega)
  have hΔ0 : ∀ j : ℕ, j < t → IsUnit ((Polynomial.Chebyshev.S k j).eval δ) :=
    fun j hj => hΔ j (by omega)
  rw [jwKaroubi_of_isUnit hΔ, jwKaroubi_of_isUnit hΔ1, jwKaroubi_of_isUnit hΔ0]
  exact Idempotents.Karoubi.exists_biproduct_of_eq_add
    (A := TLCat.obj k δ (t + 2)) (B := TLCat.obj k δ t)
    (TL.addStrand k δ (t + 1) (jonesWenzl k δ (t + 1))).asHom
    (jonesWenzl k δ (t + 2)).asHom
    (wenzlSummand k δ t).asHom (jonesWenzl k δ t).asHom
    (fusionCup k δ t) (fusionCap k δ t)
    (congrArg End.asHom (addStrand_jonesWenzl_eq_add δ t))
    (congrArg End.asHom (jonesWenzl_mul_self hΔ))
    (congrArg End.asHom (wenzlSummand_mul_jonesWenzl hΔ))
    (congrArg End.asHom (jonesWenzl_mul_wenzlSummand hΔ)) (fusionCup_comp_fusionCap hΔ) (fusionCap_comp_fusionCup hΔ)
    (jonesWenzl_comp_fusionCup hΔ) (fusionCap_comp_jonesWenzl hΔ)
    (congrArg End.asHom (addStrand_jonesWenzl_mul_self hΔ1)) (congrArg End.asHom (jonesWenzl_mul_self hΔ0))

end Objects

section Field

open CategoryTheory.Semisimple

variable {K : Type u} [Field K] {δ : K}

/-- **The fusion step in the quotient by the negligible morphisms.** When the Chebyshev values
`Δ 0, …, Δ (t + 1)` are not zero, the dimension of the space of morphisms from an object `V` to
the object of the Jones–Wenzl element on `t + 1` strands with a strand added is the sum of the
dimensions for the objects of the Jones–Wenzl elements on `t + 2` and on `t` strands. -/
theorem finrank_hom_fusionRight_strand (t : ℕ)
    (hΔ : ∀ j : ℕ, j < t + 2 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (V : Quotient (karoubiNegligibleRel K δ))
    [Module.Finite K
      (V ⟶ (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ (t + 2)))]
    [Module.Finite K (V ⟶ (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ t))] :
    Module.finrank K (V ⟶ (fusionRight
        ((Idempotents.toKaroubi (TLCat K δ)).obj (TLCat.obj K δ 1))).obj
          ((Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ (t + 1)))) =
      Module.finrank K
          (V ⟶ (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ (t + 2))) +
        Module.finrank K
          (V ⟶ (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ t)) := by
  obtain ⟨i₁, p₁, i₂, p₂, h₁, h₂, h₁₂, h₂₁, hsum⟩ :=
    exists_biproduct_karoubiTensor_strand (k := K) (δ := δ) t
      fun j hj => isUnit_iff_ne_zero.mpr (hΔ j hj)
  let Q := Quotient.functor (karoubiNegligibleRel K δ)
  exact finrank_hom_of_binary_map Q i₁ p₁ i₂ p₂ h₁ h₂ h₁₂ h₂₁ hsum V

/-- **The fusion rules of SU(2) at level `k` from a Schur family.** Let the Chebyshev values
`Δ 0, …, Δ k` at the loop value be nonzero, and in the idempotent completion of the
Temperley–Lieb category divided by its negligible morphisms let the objects `f_0, …, f_k` of the
Jones–Wenzl elements on at most `k` strands be a Hom-orthogonal family of nonzero objects with
scalar endomorphisms such that every object is a finite direct sum of members of the family, and
let the object `f_(k + 1)` be zero. Then for `a, b ≤ k` the object `f_a ⊗ f_b` is the direct sum
of the `f_c`, each once, over the `c` with `|a - b| ≤ c ≤ min (a + b, 2 k - a - b)` and
`c ≡ a + b` modulo `2`, and for `c ≤ k` the space of morphisms from `f_c` to `f_a ⊗ f_b` has
dimension `1` for these `c` and `0` for the others. -/
theorem fusion_rules_of_schur (k : ℕ) (hk : 1 ≤ k)
    (hΔ : ∀ l : ℕ, l < k + 1 → (Polynomial.Chebyshev.S K l).eval δ ≠ 0)
    (o : HomOrthogonal fun i : Fin (k + 1) =>
      (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i))
    (hs : ∀ (i : Fin (k + 1))
      (f : (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i) ⟶
        (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)),
      ∃ c : K, f = c • 𝟙 _)
    (h0 : ∀ i : Fin (k + 1),
      𝟙 ((Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)) ≠ 0)
    (hdec : ∀ Y : Quotient (karoubiNegligibleRel K δ), Nonempty (Decomposition
      (fun i : Fin (k + 1) =>
        (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)) Y))
    (hzero : Limits.IsZero
      ((Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ (k + 1))))
    (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    (∃ B : Limits.Bicone
        (fun c : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
            (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
            (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} =>
          (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ c.1)),
      Nonempty B.IsBilimit ∧
        Nonempty ((Quotient.functor (karoubiNegligibleRel K δ)).obj
          (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ b)) ≅ B.pt)) ∧
    ∀ c : ℕ, c ≤ k →
      Module.finrank K
        ((Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ c) ⟶
          (Quotient.functor (karoubiNegligibleRel K δ)).obj
            (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ b))) =
        if |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
            (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
            (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2] then 1 else 0 := by
  classical
  let Q := Quotient.functor (karoubiNegligibleRel K δ)
  let X : ℕ → Quotient (karoubiNegligibleRel K δ) := fun i => Q.obj (jwKaroubi K δ i)
  let strand : Idempotents.Karoubi (TLCat K δ) :=
    (Idempotents.toKaroubi (TLCat K δ)).obj (TLCat.obj K δ 1)
  have hfin : ∀ (c : Fin (k + 1)) (Z : Quotient (karoubiNegligibleRel K δ)),
      Module.Finite K (X c ⟶ Z) := fun c Z => (hdec Z).some.finite_hom o hs h0 c
  have hfam : ∀ c d : ℕ, c ≤ k → d ≤ k →
      Module.finrank K (X c ⟶ X d) = if c = d then 1 else 0 := fun c d hc hd =>
    (finrank_hom_family (k := K) o hs h0 ⟨c, by omega⟩ ⟨d, by omega⟩).trans
      (if_congr Fin.mk_eq_mk rfl rfl)
  -- the rule for one more strand
  have hF : ∀ c d : ℕ, c ≤ k → d ≤ k →
      Module.finrank K (X c ⟶ (fusionRight strand).obj (X d)) =
        if c = d + 1 ∨ c + 1 = d then 1 else 0 := by
    intro c d hc hd
    rcases d with _ | t
    · have h1 : (fusionRight strand).obj (X 0) = X 1 := by
        change Q.obj (karoubiTensor (jwKaroubi K δ 0) strand) = Q.obj (jwKaroubi K δ 1)
        rw [jwKaroubi_zero, jwKaroubi_one, karoubiTensor_zero_one]
      rw [h1, hfam c 1 hc hk]
      exact if_congr (by omega) rfl rfl
    · have : Module.Finite K (X c ⟶ Q.obj (jwKaroubi K δ (t + 2))) := hfin ⟨c, by omega⟩ _
      have : Module.Finite K (X c ⟶ Q.obj (jwKaroubi K δ t)) := hfin ⟨c, by omega⟩ _
      have h1 := finrank_hom_fusionRight_strand (δ := δ) t (fun j hj => hΔ j (by omega)) (X c)
      refine h1.trans ?_
      have h2 : Module.finrank K (X c ⟶ Q.obj (jwKaroubi K δ (t + 2))) =
          if c = t + 2 then 1 else 0 := by
        by_cases ht : t + 2 ≤ k
        · exact hfam c (t + 2) hc ht
        · have ht' : t + 2 = k + 1 := by omega
          rw [ite_eq_right (by omega), ht']
          have : Subsingleton (X c ⟶ Q.obj (jwKaroubi K δ (k + 1))) :=
            ⟨fun f g => hzero.eq_of_tgt f g⟩
          exact Module.finrank_zero_of_subsingleton
      rw [h2, hfam c t hc (by omega)]
      split_ifs <;> omega
  -- the dimensions, in linear form
  have hdim : ∀ c : ℕ, c ≤ k →
      Module.finrank K (X c ⟶ Q.obj (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ b))) =
        if a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0
          then 1 else 0 := by
    intro c hc
    refine finrank_hom_of_pieri (K := K) k X o hs h0 hdec (fusionRight strand)
      (fusionLeft (jwKaroubi K δ a)) a ha ⟨eqToIso ?_⟩ ⟨eqToIso ?_⟩ (fun d _ => ⟨eqToIso ?_⟩)
      hF b c hb hc
    · change Q.obj (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ 0)) = Q.obj (jwKaroubi K δ a)
      rw [jwKaroubi_zero, karoubiTensor_zero]
    · change Q.obj (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ 1)) =
        Q.obj (karoubiTensor (jwKaroubi K δ a) strand)
      rw [jwKaroubi_one]
    · change Q.obj (karoubiTensor (jwKaroubi K δ a) (karoubiTensor (jwKaroubi K δ d) strand)) =
        Q.obj (karoubiTensor (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ d)) strand)
      rw [karoubiTensor_karoubiTensor_strand]
  have hdim' : ∀ c : ℕ, c ≤ k →
      Module.finrank K (X c ⟶ Q.obj (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ b))) =
        if |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
            (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
            (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2] then 1 else 0 := fun c hc =>
    (hdim c hc).trans (if_congr (fusion_cond_iff k a b c).symm rfl rfl)
  refine ⟨?_, fun c hc => (hdim' c hc).trans (if_congr Iff.rfl rfl rfl)⟩
  -- the bicone
  obtain ⟨D⟩ := hdec (Q.obj (karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ b)))
  obtain ⟨B, hB, ⟨hbil⟩⟩ := D.exists_bicone_of_finrank o hs h0
    (fun i : Fin (k + 1) => |(a : ℤ) - (b : ℤ)| ≤ ((i : ℕ) : ℤ) ∧
      ((i : ℕ) : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
      ((i : ℕ) : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2])
    (fun i => (hdim' i (by have := i.2; omega)).trans (if_congr Iff.rfl rfl rfl))
  let e : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
        (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
        (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} ≃
      {i : Fin (k + 1) // |(a : ℤ) - (b : ℤ)| ≤ ((i : ℕ) : ℤ) ∧
        ((i : ℕ) : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
        ((i : ℕ) : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} :=
    { toFun := fun c => ⟨⟨c.1, by
        have h := c.2.2.1
        rw [le_min_iff] at h
        omega⟩, c.2⟩
      invFun := fun i => ⟨i.1.1, i.2⟩
      left_inv := fun c => rfl
      right_inv := fun i => rfl }
  exact ⟨B.whisker e, ⟨(B.whiskerIsBilimitIff e).symm hbil⟩, ⟨eqToIso hB.symm⟩⟩

end Field

end CatLib.TemperleyLieb
