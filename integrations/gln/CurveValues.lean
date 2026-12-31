/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:23:34 +08:00
-/
import integrations.gln.MarkedCover

/-! # Reading the value of a regular function at a geometric point -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open IsLocalRing
variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]

def constantMap (w : HPlace K E) : K →+* w.1 :=
  (algebraMap K E).codRestrict w.1 w.2.1

def constantResidue (w : HPlace K E) : K →+* ResidueField w.1 :=
  (residue _).comp (constantMap w)

omit [IsAlgClosed K] in
theorem residue_iff (w : HPlace K E) (x y : w.1) :
    residue _ x = residue _ y ↔ w.1.valuation (x.val - y.val) < 1 := by
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  rfl

variable (H : IsFunField K E)

include H in
theorem constants_onto (w : HPlace K E) : Function.Surjective (constantResidue w) := by
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective x
  obtain ⟨c,e⟩ := exists_const_valuation_sub_lt_one_of_deg_one w
    ((CBaseT_base K E H).2.2.2.2.2.1 w) _ y.2
  exact ⟨c,((residue_iff w y (constantMap w c)).mpr e).symm⟩

def readAt (w : HPlace K E) : w.1 →+* K :=
  ((RingEquiv.ofBijective (constantResidue w)
    ⟨(constantResidue w).injective,constants_onto H w⟩).symm.toRingHom).comp (residue w.1)

def value (w : HPlace K E) (f : E) : K :=
  if h : f ∈ w.1 then readAt H w ⟨f,h⟩ else 0

theorem read (w : HPlace K E) (f : w.1) : value H w f.val = readAt H w f := by
  rw [value,dite_eq_left f.property]

theorem value_iff (w : HPlace K E) {f : E} (m : f ∈ w.1) (c : K) :
    value H w f = c ↔ w.1.valuation (f - algebraMap K E c) < 1 := by
  let e := RingEquiv.ofBijective (constantResidue w)
    ⟨(constantResidue w).injective,constants_onto H w⟩
  rw [value,dite_eq_left m]
  change e.symm (residue w.1 ⟨f,m⟩) = c ↔ _
  rw [e.symm_apply_eq]
  exact residue_iff w _ (constantMap w c)

theorem read_const (w : HPlace K E) (c : K) : readAt H w (constantMap w c) = c := by
  rw [← read]
  exact (value_iff H w (w.2.1 c) c).mpr (by simp)

theorem diff (w : HPlace K E) {f g : E} (m : f ∈ w.1) (t : g ∈ w.1) :
    value H w f = value H w g ↔ w.1.valuation (f-g) < 1 := by
  rw [value,value,dite_eq_left m,dite_eq_left t,readAt,RingHom.comp_apply,RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,EmbeddingLike.apply_eq_iff_eq]
  exact residue_iff w _ _

theorem zero (w : HPlace K E) : value H w 0 = 0 := by
  rw [value,dite_eq_left w.1.zero_mem]
  exact map_zero (readAt H w)

theorem add (w : HPlace K E) {f g : E} (m : f ∈ w.1) (t : g ∈ w.1) :
    value H w (f+g) = value H w f + value H w g := by
  rw [value,value,value,dite_eq_left m,dite_eq_left t,dite_eq_left (w.val.add_mem _ _ m t)]
  exact map_add (readAt H w) ⟨f,m⟩ ⟨g,t⟩

theorem smul (w : HPlace K E) (c : K) {f : E} (m : f ∈ w.1) :
    value H w (c • f) = c * value H w f := by
  rw [Algebra.smul_def,value,value,dite_eq_left m,dite_eq_left (w.val.mul_mem _ _ (w.2.1 c) m)]
  exact (map_mul (readAt H w) (constantMap w c) ⟨f,m⟩).trans (by rw [read_const])

theorem evaluate {p : ℕ} (w : HPlace K E) (x : E) (mx : x ∈ w.val)
    (f : Fin p → E) (mf : ∀ j, f j ∈ w.val) (c : K) :
    value H w (expand (shift x c) f) =
      ∑ j : Fin p, (value H w x - c)^(j : ℕ) * (value H w (f j))^p := by
  let y : w.val := ⟨x,mx⟩
  let g : Fin p → w.val := fun j => ⟨f j,mf j⟩
  let t := fun j : Fin p => (y - constantMap w c)^(j : ℕ) * (g j)^p
  have e : expand (shift x c) f = (∑ j, t j : w.1).val := by
    change _ = w.1.subtype (∑ j, t j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [t]
    rw [map_mul,map_pow,map_pow,map_sub]
    rfl
  rw [e,read,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [t]
  rw [map_mul,map_pow,map_pow,map_sub,read_const,← read,← read]

variable [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]
variable {p n : ℕ} {B : Type} {b : B → K}
namespace Bounds
variable (H : Bounds K E p n b)

theorem regular_at {w : HPlace K E} (z : tag b w = none)
    {h : ℕ} {f : E} (hf : f ∈ H.marks.level h) : f ∈ w.1 := by
  have m := H.marks.mem_level.mp hf w
  rw [Marked.budgetAt,ite_eq_left (show H.marks.tag w = none from z),neg_zero] at m
  exact (regular (curve K E) w f).mp m

variable {I : Type} {a : I → K}

/-- One point above each sampled base value suffices. -/
structure Points (E : Type) [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
    [Algebra.IsSeparable (RatFunc K) E] (b : B → K) (a : I → K) where
  w : I → HPlace K E
  locates : ∀ i, loc (w i) = some (a i)
  free : ∀ i, tag b (w i) = none

def samples (P : Points E b a) : Samples H.marks a where
  ev f i := value (curve K E) (P.w i) f
  zero := funext fun i => zero _ _
  add f m g t := funext fun i => add _ _ (H.regular_at (P.free i) m) (H.regular_at (P.free i) t)
  smul c f m := funext fun i => smul _ _ c (H.regular_at (P.free i) m)
  expansion h f m c i := by
    have mx := (coord_regular (P.w i)).mp (at_ordinary (P.free i))
    have e := (value_iff (curve K E) (P.w i) mx (a i)).mpr
      ((has_value _ _).mp (P.locates i))
    rw [evaluate _ _ _ mx f (fun j => H.regular_at (P.free i) (m j)),e]

theorem separates [Finite B] (P : Points E b a) (inj : Function.Injective a)
    (s : Finset I) {h : ℕ} (big : Nat.card (Option B) * n * h < s.card)
    (f) (m : f ∈ H.marks.level h) (g) (t : g ∈ H.marks.level h)
    (eq : ∀ i ∈ s, (H.samples P).ev f i = (H.samples P).ev g i) : f = g := by
  have jw : Function.Injective P.w := by
    intro i j e
    exact inj (Option.some.inj ((P.locates i).symm.trans (e ▸ P.locates j)))
  obtain ⟨T,setT,small⟩ := H.pole_set
  by_contra ne
  have many : (s.image P.w).card ≤ T.card * h := by
    apply count (curve K E) (sub_ne_zero.mpr ne)
    · intro w l
      obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp l
      exact (diff _ _ (H.regular_at (P.free i) m) (H.regular_at (P.free i) t)).mp (eq i u)
    intro w
    have d := H.marks.mem_level.mp ((H.marks.level h).sub_mem m t) w
    by_cases u : H.marks.tag w = none <;> simpa [setT,Marked.budgetAt,u] using! d
  rw [Finset.card_image_of_injective _ jw] at many
  exact Nat.not_le_of_gt big (many.trans (Nat.mul_le_mul_right _ small))

end Bounds

end CatLib.Frobenius.Gln.TameLine
