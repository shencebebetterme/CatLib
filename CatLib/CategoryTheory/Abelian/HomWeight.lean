/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:41:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.HomLengthBound
public import CatLib.CategoryTheory.Abelian.FiniteSumSplit

/-! # Forcing extension of morphisms using composition factors

Weight each simple by its Hom dimension into Q. If an exact operation F
takes Q to n copies of Q and expands these Hom dimensions by at least n,
then every simple quotient S of Q attains the Hom bound on F(S).
Consequently maps from subobjects of F(S) into Q extend to F(S).
-/

@[expose] public section
noncomputable section
namespace CatLib.HomWeight
open CategoryTheory Limits Module
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [LocallyFinite k C] (Q : C)

def weight (X : C) : ℕ :=
  ((LocallyFinite.finite_length (k := k) X).some.factors.map
    (fun i => finrank k (i.rep ⟶ Q))).sum

local notation "w" => weight k Q

theorem of_series {X : C} (s : ObjectCompositionSeries X) :
    w X = (s.factors.map (fun i => finrank k (i.rep ⟶ Q))).sum := by
  unfold weight
  rw [ObjectCompositionSeries.jordanHolder _ s]

theorem iso {X Y : C} (e : X ≅ Y) : w X = w Y := by
  unfold weight
  rw [ObjectCompositionSeries.jordanHolder_of_iso _ (LocallyFinite.finite_length (k := k) Y).some e]

theorem add (S : ShortComplex C) (h : S.ShortExact) :
    w S.X₂ = w S.X₁ + w S.X₃ := by
  have t := ObjectCompositionSeries.factors_add h
    (LocallyFinite.finite_length (k := k) S.X₁).some
    (LocallyFinite.finite_length (k := k) S.X₂).some
    (LocallyFinite.finite_length (k := k) S.X₃).some
  unfold weight
  rw [t,Multiset.map_add,Multiset.sum_add]

theorem simple (X : C) [Simple X] : w X = finrank k (X ⟶ Q) := by
  have t : (ShortComplex.mk _ _ (kernel.condition (𝟙 X))).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  rw [of_series k Q (.snoc _ t inferInstance (.zero (isZero_kernel_of_mono _)))]
  simpa only [ObjectCompositionSeries.factors,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,add_zero] using
    (Linear.homCongr k (SimpleClass.repOfIso X) (Iso.refl Q)).finrank_eq

theorem le (X : C) : finrank k (X ⟶ Q) ≤ w X := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero h =>
    let : Subsingleton (_ ⟶ Q) := ⟨h.eq_of_src⟩
    simp [finrank_zero_of_subsingleton]
  | snoc S ex hs prev ih =>
    rw [add k Q S ex,simple k Q S.X₃]
    exact (finrank_shortExact_hom_le k Q S ex).trans (Nat.add_le_add_right ih _)

theorem copies (n : ℕ) : w (⨁ fun _ : Fin n => Q) = n * w Q := by
  induction n with
  | zero =>
    have h : IsZero (⨁ fun _ : Fin 0 => Q) := (IsZero.iff_id_eq_zero _).mpr
      (biproduct.hom_ext _ _ (fun j => Fin.elim0 j))
    rw [of_series k Q (.zero h),zero_mul]
    rfl
  | succ n ih =>
    let e := splitFinCopies Q (Nat.le_succ n)
    rw [iso k Q e]
    refine (add k Q _ (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact).trans ?_
    rw [ih,show n+1-n = 1 by omega,iso k Q (biproductUniqueIso (fun _ : Fin 1 => Q)),Nat.succ_mul]

theorem extension {X Y : C} (i : Y ⟶ X) [Mono i] (h : w X = finrank k (X ⟶ Q)) :
    Function.Surjective (Linear.leftComp k Q i) := by
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have ex : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let j := Linear.leftComp k Q S.g
  let q := Linear.leftComp k Q i
  have := ex.epi_g
  have hj : Function.Injective j := fun _ _ e => (cancel_epi S.g).mp e
  have ker : q.ker = j.range := by
    ext f
    refine ⟨fun a => ex.exact.desc' f a,?_⟩
    rintro ⟨g,rfl⟩
    exact show i ≫ cokernel.π i ≫ g = 0 by simp
  have t := q.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj hj,← h,add k Q S ex] at t
  have a := le k Q S.X₃
  have b := le k Q Y
  change finrank k q.range + _ = w Y + _ at t
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq ((q.range.finrank_le).antisymm (by omega))

/-- The operation only needs to respect short exact sequences at the
level of their three objects. -/
theorem split {n : ℕ} (F : C → C)
    (ex : ∀ S : ShortComplex C, S.ShortExact →
      w (F S.X₂) = w (F S.X₁) + w (F S.X₃))
    (free : F Q ≅ ⨁ fun _ : Fin n => Q)
    (growth : ∀ Y, n * finrank k (Y ⟶ Q) ≤ finrank k (F Y ⟶ Q))
    {A : C} [Simple A] (p : Q ⟶ A) [Epi p] (i : Q ⟶ F A) [Mono i] :
    ∃ r : F A ⟶ Q, i ≫ r = 𝟙 Q := by
  have bound (Y : C) : n * w Y ≤ w (F Y) := by
    obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) Y
    induction s with
    | zero h => simp [of_series k Q (.zero h),ObjectCompositionSeries.factors]
    | snoc S hs t prev ih =>
      rw [add k Q S hs,Nat.mul_add,ex S hs,simple k Q S.X₃]
      exact Nat.add_le_add ih ((growth _).trans (le k Q _))
  have eq := (iso k Q free).trans (copies k Q n)
  have exactSeq : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have e : w (F Q) = w (F (kernel p)) + w (F A) := ex _ exactSeq
  have d : w Q = w (kernel p) + w A := add k Q _ exactSeq
  rw [e,d,Nat.mul_add,simple k Q A] at eq
  have b := bound (kernel p)
  have t := growth A
  exact extension k Q i ((le k Q (F A)).antisymm (by omega)).symm (𝟙 Q)

end CatLib.HomWeight
