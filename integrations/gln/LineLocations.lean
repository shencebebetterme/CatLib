/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:20:55 +08:00
-/
import integrations.gln.OrdersOnCurves
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.ValuationLemmas

/-! # Locations and orders of translates on a finite cover of a line -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open RatFuncValuations RatFuncLinearPrimes RatFuncFinitePlaces
variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]

def line (a : Option K) : HPlace K (RatFunc K) := pl (a.map ue)

theorem line_surjective (w : HPlace K (RatFunc K)) : ∃ a, line a = w := by
  obtain ⟨o,rfl⟩ := pl_surjective₃ w
  cases o with
  | none => exact ⟨none,rfl⟩
  | some u =>
    have deg := (CBaseT_base K (RatFunc K) isFunField).2.2.2.2.2.1
    have reg : (RatFunc.X : RatFunc K) ∈ (pl (some u)).val := by
      change wv (some u) _ ≤ 1
      simpa using wv_some_polynomial_le_one u Polynomial.X
    obtain ⟨c,z⟩ := exists_const_valuation_sub_lt_one_of_deg_one _ (deg _) _ reg
    rw [show algebraMap K (RatFunc K) c = RatFunc.C c from rfl] at z
    have h := (wv_some_X_sub_C_ne_one_iff u c).mp fun eq =>
      z.ne ((val_one_iff (some u) _).mpr eq)
    exact ⟨some c,by rw [h]; rfl⟩

section
omit [IsAlgClosed K]

theorem line_injective : Function.Injective (line (K := K)) := by
  intro a b h
  have e : a.map ue = b.map ue := projectiveLinePlace_inj h
  cases a <;> cases b <;> simp_all only [Option.map_none,Option.map_some,
    reduceCtorEq,Option.some.injEq,(show Function.Injective (@ue K _) from @ue_injective K _).eq_iff]

theorem finite_unif (a : K) : IsUnif (line (some a)) (RatFunc.X - RatFunc.C a) :=
  (isUnif_iff _ _).mpr (wv_ue_X_sub_C_self a)

theorem infinite_unif (a : K) : IsUnif (line none) (RatFunc.X - RatFunc.C a)⁻¹ := by
  apply (isUnif_iff none _).mpr
  rw [map_inv₀,wv_none_X_sub_C,WithZero.exp_neg]

theorem away {a c : K} (h : a ≠ c) :
    (line (some a)).val.valuation (RatFunc.X - RatFunc.C c) = 1 :=
  (val_one_iff (some (ue a)) _).mpr <| by
    by_contra ne
    exact h (ue_injective ((wv_some_X_sub_C_ne_one_iff _ _).mp ne))

end

variable [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]

theorem curve (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E] : IsFunField K E :=
  (fundamentalIdentityRamification_holds K (RatFunc K) E isFunField inferInstance inferInstance).1

def below (w : HPlace K E) : HPlace K (RatFunc K) :=
  ⟨w.val.comap (algebraMap (RatFunc K) E),fun c => by
    rw [ValuationSubring.mem_comap,← IsScalarTower.algebraMap_apply]
    exact w.property.1 c,fun h => w.property.2 (valuationSubring_eq_top_of_comap_eq_top₃ _ h)⟩

def loc (w : HPlace K E) : Option K := (line_surjective (below w)).choose

omit [FiniteDimensional (RatFunc K) E] in
theorem lies (w : HPlace K E) : PlaceLiesOver₅ w (line (loc w)) := by
  rw [loc,(line_surjective (below w)).choose_spec]
  rfl

omit [FiniteDimensional (RatFunc K) E] in
theorem loc_iff (w : HPlace K E) (a : Option K) :
    loc w = a ↔ PlaceLiesOver₅ w (line a) := by
  constructor
  · rintro rfl
    exact lies w
  exact fun h => line_injective (Subtype.ext ((lies w).symm.trans h))

abbrev coord (K E : Type) [Field K] [Field E] [Algebra (RatFunc K) E] :=
  algebraMap (RatFunc K) E RatFunc.X

abbrev order (w : HPlace K E) := atPlace (curve K E) w

section
omit [IsAlgClosed K] [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]

theorem translate (c : K) :
    shift (coord K E) c = algebraMap (RatFunc K) E (RatFunc.X - RatFunc.C c) := by
  rw [shift,coord,map_sub,IsScalarTower.algebraMap_apply K (RatFunc K) E]
  rfl

theorem shift_ne_zero (c : K) : shift (coord K E) c ≠ 0 := by
  rw [translate]
  exact (map_ne_zero _).mpr (lin_ne_zero c)

end

theorem fiber (a : Option K) :
    ∃ S : Finset (HPlace K E), (∀ w, w ∈ S ↔ loc w = a) ∧
      S.card ≤ Module.finrank (RatFunc K) E ∧
      ∀ w ∈ S, ∃ e : ℕ, 0 < e ∧ e ≤ Module.finrank (RatFunc K) E ∧
        LiesOverWithRamificationIndex w (line a) e := by
  obtain ⟨S,e,f,g,h⟩ := (fundamentalIdentityRamification_holds K (RatFunc K) E
    isFunField inferInstance inferInstance).2 (line a)
  refine ⟨S,fun w => (f w).trans (loc_iff w a).symm,?_,fun w m =>
    ⟨e w,(g w m).1,?_,(g w m).2⟩⟩
  · rw [← h]
    simpa using Finset.sum_le_sum (s := S) (f := fun _ => 1) (g := e)
      (fun w m => (g w m).1)
  · rw [← h]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) m

theorem has_index (w : HPlace K E) :
    ∃ e : ℕ, 0 < e ∧ e ≤ Module.finrank (RatFunc K) E ∧
        LiesOverWithRamificationIndex w (line (loc w)) e := by
  obtain ⟨S,h,_,g⟩ := fiber (E := E) (loc w)
  exact g w ((h w).mpr rfl)

def ramIndex (w : HPlace K E) := (has_index w).choose

theorem ram (w : HPlace K E) :
    0 < ramIndex w ∧ ramIndex w ≤ Module.finrank (RatFunc K) E ∧
      LiesOverWithRamificationIndex w (line (loc w)) (ramIndex w) :=
  (has_index w).choose_spec

theorem order_finite (w : HPlace K E) {a : K} (h : loc w = some a) :
    (order w).v (shift (coord K E) a) = ramIndex w := by
  obtain ⟨t,ht⟩ := unif (curve K E) w
  have r := (ram w).2.2
  rw [h] at r
  apply (ord_eq _ ht (shift_ne_zero a) _).mpr
  rw [translate,zpow_natCast]
  exact r.2 _ _ (finite_unif a) ht

theorem order_infinite (w : HPlace K E) (h : loc w = none) (a : K) :
    (order w).v (shift (coord K E) a) = -(ramIndex w : ℤ) := by
  obtain ⟨t,ht⟩ := unif (curve K E) w
  have r := (ram w).2.2
  rw [h] at r
  apply (ord_eq _ ht (shift_ne_zero a) _).mpr
  rw [translate,zpow_neg,zpow_natCast,← r.2 _ _ (infinite_unif a) ht,map_inv₀,map_inv₀,inv_inv]

theorem order_else (w : HPlace K E) {a : K} (h : loc w = some a) {c : K} (ne : a ≠ c) :
    (order w).v (shift (coord K E) c) = 0 := by
  obtain ⟨t,ht⟩ := unif (curve K E) w
  apply (ord_eq _ ht (shift_ne_zero c) _).mpr
  rw [translate,zpow_zero]
  exact valuation_algebraMap_eq_one_of_place_over ((loc_iff w _).mp h) (away ne)

theorem has_value (w : HPlace K E) (c : K) :
    loc w = some c ↔ w.1.valuation (shift (coord K E) c) < 1 := by
  rw [← positive (curve K E) w (shift_ne_zero c)]
  change loc w = some c ↔ 0 < (order w).v (shift (coord K E) c)
  have pos := (ram w).1
  cases e : loc w with
  | none => rw [order_infinite w e]; simp
  | some a =>
    rw [Option.some.injEq]
    by_cases y : a = c
    · subst a
      rw [order_finite w e]
      simp [pos]
    rw [order_else w e y]
    simp [y]

theorem coord_regular (w : HPlace K E) :
    loc w ≠ none ↔ coord K E ∈ w.val := by
  rw [← regular (curve K E),← show shift (coord K E) (0 : K) = coord K E from by simp [shift],
    OrderAt.AtLeast,or_iff_right (shift_ne_zero _)]
  change loc w ≠ none ↔ 0 ≤ (order w).v _
  have pos := (ram w).1
  cases e : loc w with
  | none => rw [order_infinite w e]; simp [pos.ne']
  | some a =>
    by_cases y : a = 0
    · subst a
      rw [order_finite w e]
      simp
    rw [order_else w e y]
    simp

end CatLib.Frobenius.Gln.TameLine
