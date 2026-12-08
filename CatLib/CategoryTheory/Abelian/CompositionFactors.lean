module

public import CatLib.TensorCategory.FiniteTensor
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Projective covers count composition factors (EGNO (1.7))

A cover is defined by the minimality of its projective source. First we show
that every endomorphism of the source lying over the identity is invertible.
This lets us identify maps from a cover to simple objects. Exactness of Hom from
a projective then extends the count along a composition series.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter
open scoped Classical

namespace CatLib

universe w v u

/-- In a finite-dimensional algebra over `k`, a positive power `a^n` has a
generalized inverse. Both the left and the right multiplication ranges stabilize. -/
theorem exists_power_generalizedInverse (k : Type w) [Field k] {A : Type*} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (a : A) : ∃ (n : ℕ) (_ : 0 < n) (b : A),
      a ^ n * b * a ^ n = a ^ n := by
  let L := LinearMap.mulLeft k a
  let R := LinearMap.mulRight k a
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (L.eventually_iInf_range_pow_eq.and R.eventually_iInf_range_pow_eq)
  let n := N + 1
  have hn := hN n (Nat.le_succ _)
  have hnn := hN (n+n) (show N ≤ n+n by dsimp [n]; omega)
  have hl : a ^ n ∈ LinearMap.range (L ^ (n+n)) := by
    rw [← hnn.1, hn.1]
    exact ⟨1, by simp [L]⟩
  have hr : a ^ n ∈ LinearMap.range (R ^ (n+n)) := by
    rw [← hnn.2, hn.2]
    exact ⟨1, by simp [R]⟩
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hr
  change ((LinearMap.mulLeft k a) ^ (n+n)) x = a ^ n at hx
  change ((LinearMap.mulRight k a) ^ (n+n)) y = a ^ n at hy
  rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, pow_add] at hx
  rw [LinearMap.pow_mulRight, LinearMap.mulRight_apply, pow_add] at hy
  refine ⟨n, Nat.succ_pos _, x, ?_⟩
  calc
    a ^ n * x * a ^ n = (y * (a ^ n * a ^ n)) * x * a ^ n := by rw [hy]
    _ = y * ((a ^ n * a ^ n) * x) * a ^ n := by simp only [mul_assoc]
    _ = a ^ n := by rw [hx, mul_assoc, hy]

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (k : Type w) [Field k] [Linear k C]

/-- If `t ≫ b ≫ t = t`, the image of `t` is a retract of its source: the
section of the image quotient is `image.ι t ≫ b`. -/
def retractImageOfGeneralizedInverse {P : C} (t b : P ⟶ P) (h : t ≫ b ≫ t = t) :
    Retract (image t) P where
  i := image.ι t ≫ b
  r := factorThruImage t
  retract := by
    apply (cancel_epi (factorThruImage t)).1
    apply (cancel_mono (image.ι t)).1
    simpa [Category.assoc, image.fac_assoc] using h

/-- For an endomorphism `u` of the source of a cover `p`, `u ≫ p = p` forces
`u` to be an isomorphism. Apply cover minimality to the projective stable image
of a power of `u`. -/
theorem IsProjectiveCover.isIso_over [LocallyFinite k C] {P X : C} {p : P ⟶ X}
    (hp : IsProjectiveCover p) (u : End P) (hu : u.asHom ≫ p = p) : IsIso u.asHom := by
  have : FiniteDimensional k (End P) := End.linearEquiv.symm.finiteDimensional
  have := hp.projective
  have := hp.epi
  obtain ⟨n, hn, b, h⟩ := exists_power_generalizedInverse k u
  let t := (u ^ n).asHom
  have ht : t ≫ b.asHom ≫ t = t := congrArg End.asHom h
  have hpow (m : ℕ) : (u ^ m).asHom ≫ p = p := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, Category.assoc, ih, hu]
  have r := retractImageOfGeneralizedInverse t b.asHom ht
  have : Projective (image t) := r.projective
  have : Epi (image.ι t ≫ p) := epi_of_epi_fac
    (show factorThruImage t ≫ image.ι t ≫ p = p by rw [image.fac_assoc]; exact hpow n)
  obtain ⟨g, hg, _⟩ := hp.factors (image.ι t ≫ p) inferInstance inferInstance
  have := isIso_of_epi_end k (factorThruImage t ≫ g)
  have : Mono (factorThruImage t) := mono_of_mono _ g
  have : Mono t := by rw [← image.fac t]; infer_instance
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : Mono (u.asHom ≫ (u ^ m).asHom) := by simpa [t, pow_succ] using ‹Mono t›
  have : Mono u.asHom := mono_of_mono _ (u ^ m).asHom
  let L := Linear.rightComp k P u.asHom
  have hinj : Function.Injective L := fun _ _ eq ↦ (cancel_mono u.asHom).1 eq
  obtain ⟨v, hv⟩ := L.surjective_of_injective hinj (𝟙 P)
  have : IsSplitEpi u.asHom := IsSplitEpi.mk' ⟨v, hv⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- A projective cover `p` is essential: if a map `f` still surjects onto the
quotient after composition with `p`, then `f` already surjects onto the cover. -/
theorem IsProjectiveCover.epi_of_comp [LocallyFinite k C] {P X A : C} {p : P ⟶ X}
    (hp : IsProjectiveCover p) (f : A ⟶ P) [Epi (f ≫ p)] : Epi f := by
  have := hp.projective
  let s := Projective.factorThru p (f ≫ p)
  have := hp.isIso_over k (.of (s ≫ f)) (by simp [s, Category.assoc])
  exact epi_of_epi s f

/-- The projective cover of a simple object is indecomposable (§1.8). In a
biproduct decomposition one of the two summands must surject onto the simple
object, and essentiality then makes its inclusion an isomorphism. -/
theorem IsProjectiveCover.indecomposable [LocallyFinite k C] {P X : C} {p : P ⟶ X}
    (hp : IsProjectiveCover p) [Simple X] : Indecomposable P := by
  have := hp.epi
  refine ⟨fun hP ↦ Simple.not_isZero X (IsZero.of_epi p hP), ?_⟩
  intro Y Z e
  let f := e.inv ≫ p
  by_cases h : biprod.inl ≫ f = 0
  · have h' : biprod.inr ≫ f ≠ 0 := by
      intro zero
      have hf : f = 0 := biprod.hom_ext' _ _ (by simpa using h) (by simpa using zero)
      exact Simple.not_isZero X (IsZero.of_epi_eq_zero (e.inv ≫ p) hf)
    have : Epi ((biprod.inr ≫ e.inv) ≫ p) := epi_of_nonzero_to_simple (by simpa [f] using h')
    have := hp.epi_of_comp k (biprod.inr ≫ e.inv)
    have : Epi (biprod.inr : Z ⟶ Y ⊞ Z) := by
      simpa using (inferInstance : Epi ((biprod.inr ≫ e.inv) ≫ e.hom))
    left
    exact IsZero.of_epi_eq_zero (biprod.fst : Y ⊞ Z ⟶ Y)
      ((cancel_epi (biprod.inr : Z ⟶ Y ⊞ Z)).1 (by simp))
  · have : Epi ((biprod.inl ≫ e.inv) ≫ p) := epi_of_nonzero_to_simple (by simpa [f] using h)
    have := hp.epi_of_comp k (biprod.inl ≫ e.inv)
    have : Epi (biprod.inl : Y ⟶ Y ⊞ Z) := by
      simpa using (inferInstance : Epi ((biprod.inl ≫ e.inv) ≫ e.hom))
    right
    exact (Biprod.isIso_inl_iff_isZero Y Z).mp (isIso_of_mono_of_epi _)

/-- Every map from the cover `p` of a simple object `X` to a simple `Y` factors
through `X`. Thus precomposition with `p` is a linear equivalence on these Hom spaces. -/
def IsProjectiveCover.homToSimpleEquiv [LocallyFinite k C] {P X : C} {p : P ⟶ X}
    (hp : IsProjectiveCover p) [Simple X] (Y : C) [Simple Y] : (X ⟶ Y) ≃ₗ[k] (P ⟶ Y) := by
  have := hp.epi
  refine LinearEquiv.ofBijective (Linear.leftComp k Y p) ⟨fun _ _ h ↦ (cancel_epi p).1 h, ?_⟩
  intro f
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  have := epi_of_nonzero_to_simple hf
  have hz : kernel.ι f ≫ p = 0 := by
    by_contra h
    have := epi_of_nonzero_to_simple h
    have := hp.epi_of_comp k (kernel.ι f)
    exact hf ((cancel_epi (kernel.ι f)).1 (by simp))
  let g := Abelian.epiDesc f p hz
  have hfg : f ≫ g = p := Abelian.comp_epiDesc _ _ _
  have : Epi g := epi_of_epi_fac hfg
  have : g ≠ 0 := fun h ↦ id_nonzero X ((cancel_epi g).1 (by simp [h]))
  have := isIso_of_hom_simple this
  exact ⟨inv g, by change p ≫ inv g = f; simp [← hfg]⟩

/-- Taking maps from a projective `P` turns a short exact sequence `S` into
a short exact sequence of vector spaces, so Hom dimensions are additive. -/
theorem finrank_projectiveHom_shortExact [LocallyFinite k C] (P : C) [Projective P]
    (S : ShortComplex C) (hS : S.ShortExact) :
    Module.finrank k (P ⟶ S.X₂) = Module.finrank k (P ⟶ S.X₁) + Module.finrank k (P ⟶ S.X₃) := by
  have := hS.mono_f
  have := hS.epi_g
  let i := Linear.rightComp k P S.f
  let q := Linear.rightComp k P S.g
  have hi : Function.Injective i := fun _ _ h ↦ (cancel_mono S.f).1 h
  have hq : Function.Surjective q := fun f ↦ ⟨Projective.factorThru f S.g, by simp [q]⟩
  have exactness : q.ker = i.range := by
    ext f
    constructor
    · exact fun h ↦ hS.exact.lift' f h
    · rintro ⟨g, rfl⟩
      simp [q, i, LinearMap.mem_ker, Category.assoc]
  have h := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, exactness, LinearMap.finrank_range_of_inj hi] at h
  exact h.symm.trans (Nat.add_comm _ _)

/-- Over an arbitrary field, each occurrence of a simple `i` in `s` contributes
the dimension of its endomorphism division algebra to the dimension of maps
from its cover. All other simple factors contribute zero. -/
theorem SimpleProjectiveCovers.count_factors_mul_finrank_end [LocallyFinite k C]
    (P : SimpleProjectiveCovers C) {X : C} (s : ObjectCompositionSeries X) (i : SimpleClass C) :
    s.factors.count i * Module.finrank k (i.rep ⟶ i.rep) = P.multiplicity k i X := by
  induction s with
  | zero hX =>
    have := (hX.unique_from (P.obj i)).some
    simp [ObjectCompositionSeries.factors, SimpleProjectiveCovers.multiplicity,
      Module.finrank_zero_of_subsingleton]
  | snoc S hS hY prev ih =>
    have hEnd := ((P.isCover i).homToSimpleEquiv k S.X₃).finrank_eq
    change _ = Module.finrank k (P.obj i ⟶ S.X₂)
    rw [finrank_projectiveHom_shortExact k _ S hS, ← hEnd]
    by_cases h : SimpleClass.of S.X₃ = i
    · obtain ⟨e⟩ : Nonempty (S.X₃ ≅ i.rep) := SimpleClass.of_eq_iff.mp (h.trans i.of_rep.symm)
      have hr := (Linear.homCongr k (Iso.refl i.rep) e).finrank_eq
      simp [ObjectCompositionSeries.factors, h, Nat.add_mul, ih,
        SimpleProjectiveCovers.multiplicity, hr]
    · have hne (e : i.rep ≅ S.X₃) : False :=
        h ((SimpleClass.of_eq_iff.mpr ⟨e.symm⟩).trans i.of_rep)
      have hr := finrank_hom_simple_simple_eq_zero_of_not_iso k hne
      simp [ObjectCompositionSeries.factors, Ne.symm h, ih,
        SimpleProjectiveCovers.multiplicity, hr]

/-- Formula (1.7) for split categories: the endomorphisms of each simple `i`
are scalars, so the Hom dimension gives the unweighted number of occurrences. -/
theorem SimpleProjectiveCovers.count_factors_of_split [LocallyFinite k C] (hs : IsSplit k C)
    (P : SimpleProjectiveCovers C) {X : C} (s : ObjectCompositionSeries X) (i : SimpleClass C) :
    s.factors.count i = P.multiplicity k i X := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (hs i.rep)
  have hr : Module.finrank k (i.rep ⟶ i.rep) = 1 := by
    rw [← (End.linearEquiv (R := k) (X := i.rep)).finrank_eq, ← e.toLinearEquiv.finrank_eq,
      Module.finrank_self]
  simpa [hr] using P.count_factors_mul_finrank_end k s i

/-- Formula (1.7) over an algebraically closed field, the standing hypothesis
in Chapter 6. Schur's lemma supplies the split hypothesis. -/
theorem SimpleProjectiveCovers.count_factors [IsAlgClosed k] [LocallyFinite k C]
    (P : SimpleProjectiveCovers C) {X : C} (s : ObjectCompositionSeries X) (i : SimpleClass C) :
    s.factors.count i = P.multiplicity k i X :=
  P.count_factors_of_split k (split_of_isAlgClosed C k) s i

private theorem simple_end_finrank_pos [LocallyFinite k C] (i : SimpleClass C) :
    0 < Module.finrank k (i.rep ⟶ i.rep) := by
  have : Nontrivial (i.rep ⟶ i.rep) := ⟨𝟙 i.rep, 0, id_nonzero _⟩
  exact Module.finrank_pos

/-- Isomorphic objects of a finite abelian category have the same composition
factors over every field. Compare maps from each cover and cancel the positive
dimension of its simple quotient's endomorphism algebra. -/
theorem ObjectCompositionSeries.factors_congr [FiniteAbelianCategory k C] {X Y : C}
    (s : ObjectCompositionSeries X) (t : ObjectCompositionSeries Y) (e : X ≅ Y) :
    s.factors = t.factors := by
  apply Multiset.ext.mpr
  intro i
  let P := SimpleProjectiveCovers.choose k C
  apply Nat.eq_of_mul_eq_mul_right (simple_end_finrank_pos k i)
  rw [P.count_factors_mul_finrank_end k s i, P.count_factors_mul_finrank_end k t i]
  exact P.multiplicity_congr k P i e

/-- Jordan–Hölder invariance in a finite abelian category over any field. -/
theorem factors_eq_of_finiteAbelian [FiniteAbelianCategory k C] {X : C}
    (s t : ObjectCompositionSeries X) : s.factors = t.factors :=
  s.factors_congr k t (Iso.refl X)

/-- In a short exact sequence, the multiset of factors of the middle term
is the sum of the multisets for the subobject and quotient. -/
theorem ObjectCompositionSeries.factors_shortExact [FiniteAbelianCategory k C] (S : ShortComplex C)
    (hS : S.ShortExact) (s₁ : ObjectCompositionSeries S.X₁) (s₂ : ObjectCompositionSeries S.X₂)
    (s₃ : ObjectCompositionSeries S.X₃) : s₂.factors = s₁.factors + s₃.factors := by
  apply Multiset.ext.mpr
  intro i
  let P := SimpleProjectiveCovers.choose k C
  apply Nat.eq_of_mul_eq_mul_right (simple_end_finrank_pos k i)
  rw [Multiset.count_add, Nat.add_mul, P.count_factors_mul_finrank_end k s₁ i,
    P.count_factors_mul_finrank_end k s₂ i, P.count_factors_mul_finrank_end k s₃ i]
  exact finrank_projectiveHom_shortExact k _ S hS

variable [FiniteAbelianCategory k C]

/-- The class of an actual object in EGNO's simple basis of the Grothendieck
group (§1.5.8). Jordan–Hölder invariance allows any composition series. -/
def objectGrothendieckClass (X : C) : GrothendieckGroup C :=
  (LocallyFinite.finite_length (k := k) X).some.toGrothendieckGroup

/-- Compute the canonical class of `X` using any given composition series `s`. -/
theorem objectGrothendieckClass_eq {X : C} (s : ObjectCompositionSeries X) :
    objectGrothendieckClass k X = s.toGrothendieckGroup := by
  simp only [objectGrothendieckClass, ObjectCompositionSeries.toGrothendieckGroup,
    factors_eq_of_finiteAbelian k _ s]

/-- The class in the simple basis depends only on the isomorphism class of the object. -/
theorem objectGrothendieckClass_iso {X Y : C} (e : X ≅ Y) :
    objectGrothendieckClass k X = objectGrothendieckClass k Y := by
  simp only [objectGrothendieckClass, ObjectCompositionSeries.toGrothendieckGroup,
    ObjectCompositionSeries.factors_congr k _ (LocallyFinite.finite_length (k := k) Y).some e]

/-- The simple-basis class satisfies the defining short-exact relation of the Grothendieck group. -/
theorem objectGrothendieckClass_shortExact (S : ShortComplex C) (hS : S.ShortExact) :
    objectGrothendieckClass k S.X₂ =
      objectGrothendieckClass k S.X₁ + objectGrothendieckClass k S.X₃ := by
  let s (X : C) := (LocallyFinite.finite_length (k := k) X).some
  simp only [objectGrothendieckClass_eq k (s _), ObjectCompositionSeries.toGrothendieckGroup,
    ObjectCompositionSeries.factors_shortExact k S hS (s _) (s _) (s _), Multiset.map_add,
    Multiset.sum_add]

open CategoryTheory.MonoidalCategory

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Proposition 6.1.2 in projective coordinates, for a cover tensored on the
right by `Z`. The coefficient at the cover of `j` equals the number of factors
of class `i` in `j.rep ⊗ Zᘁ`. -/
theorem SimpleProjectiveCovers.tensorRight_coefficient (hs : IsSplit k C)
    (P : SimpleProjectiveCovers C) (i j : SimpleClass C) (Z : C)
    (s : ObjectCompositionSeries (j.rep ⊗ Zᘁ)) :
    Module.finrank k (P.obj i ⊗ Z ⟶ j.rep) = s.factors.count i :=
  (tensorRightHomLinearEquiv k (P.obj i) Z (Zᘁ) j.rep).finrank_eq.trans
    (P.count_factors_of_split k hs s i).symm

/-- The left tensor action in Proposition 6.1.2 uses the other dual. -/
theorem SimpleProjectiveCovers.tensorLeft_coefficient (hs : IsSplit k C)
    (P : SimpleProjectiveCovers C) (i j : SimpleClass C) (Z : C)
    (s : ObjectCompositionSeries ((ᘁZ) ⊗ j.rep)) :
    Module.finrank k (Z ⊗ P.obj i ⟶ j.rep) = s.factors.count i :=
  (tensorLeftHomLinearEquiv k (P.obj i) (ᘁZ) Z j.rep).finrank_eq.trans
    (P.count_factors_of_split k hs s i).symm

end CatLib
