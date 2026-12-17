/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:48:37 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FormalAssociatorGauge

/-! # The obstruction to a formal associator gauge

If all lower coefficients of the gauge square commute, its next error is a
three-cocycle. The pentagon comparison proves closedness before any appeal to
a cohomology vanishing theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FormalSeries
set_option backward.isDefEq.respectTransparency false

namespace FormalSeries.OrderAtLeast
variable {C : Type*} [Category* C] [Preadditive C] {X Y Z : FormalSeries C} {n : ℕ}

theorem lower {f : X ⟶ Y} (hf : OrderAtLeast f n) {i : ℕ} (hi : i ≤ n) :
    OrderAtLeast f i := fun j hj => hf j (hj.trans_le hi)

theorem post {f : X ⟶ Y} (hf : OrderAtLeast f n) (g : Y ⟶ Z) : OrderAtLeast (f ≫ g) n := by
  intro i hi
  rw [(hf.lower hi.le).comp_coeff, hf _ hi, Limits.zero_comp]

theorem pre {g : Y ⟶ Z} (hg : OrderAtLeast g n) (f : X ⟶ Y) : OrderAtLeast (f ≫ g) n := by
  intro i hi
  rw [(hg.lower hi.le).coeff_comp, hg _ hi, Limits.comp_zero]

/-- The degree-`n` product rule for variations that vanish modulo `tⁿ`. -/
theorem comp_difference {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : OrderAtLeast (f' - f) n) (hg : OrderAtLeast (g' - g) n) :
    coeff (f' ≫ g') n - coeff (f ≫ g) n =
      (coeff f' n - coeff f n) ≫ coeff g' 0 + coeff f 0 ≫ (coeff g' n - coeff g n) := by
  rw [← coeff_sub, show f' ≫ g' - f ≫ g = (f' - f) ≫ g' + f ≫ (g' - g) by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, sub_add_sub_cancel],
    coeff_add, hf.comp_coeff, hg.coeff_comp, coeff_sub, coeff_sub]

theorem comp_sub {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : OrderAtLeast (f' - f) n) (hg : OrderAtLeast (g' - g) n) :
    OrderAtLeast (f' ≫ g' - f ≫ g) n := by
  intro i hi
  rw [coeff_sub, (hf.lower hi.le).comp_difference (hg.lower hi.le),
    ← coeff_sub, ← coeff_sub, hf i hi, hg i hi, Limits.zero_comp, Limits.comp_zero, add_zero]

variable [MonoidalCategory C] [MonoidalPreadditive C]

theorem left {f : Y ⟶ Z} (hf : OrderAtLeast f n) (X : FormalSeries C) :
    OrderAtLeast (X ◁ f) n := by
  intro i hi
  rw [coeff_whiskerLeft, hf _ hi, MonoidalPreadditive.whiskerLeft_zero]

theorem right {f : X ⟶ Y} (hf : OrderAtLeast f n) (Z : FormalSeries C) :
    OrderAtLeast (f ▷ Z) n := by
  intro i hi
  rw [coeff_whiskerRight, hf _ hi, MonoidalPreadditive.zero_whiskerRight]

theorem left_sub {f g : Y ⟶ Z} (h : OrderAtLeast (f - g) n) (X : FormalSeries C) :
    OrderAtLeast (X ◁ f - X ◁ g) n := by
  rw [← show X ◁ (f - g) = X ◁ f - X ◁ g from (tensorLeft X).map_sub]
  exact h.left X

theorem sub_right {f g : X ⟶ Y} (h : OrderAtLeast (f - g) n) (Z : FormalSeries C) :
    OrderAtLeast (f ▷ Z - g ▷ Z) n := by
  rw [← show (f - g) ▷ Z = f ▷ Z - g ▷ Z from (tensorRight Z).map_sub]
  exact h.right Z

end FormalSeries.OrderAtLeast

namespace DavydovYetter.FormalAssociator
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- The associativity diagram for the comparison `a` commutes modulo `tⁿ`. -/
def SolvesMod (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C)) (n : ℕ) : Prop :=
  ∀ i < n, x.obstruction a i = 0

theorem defect_order (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C)) {n : ℕ}
    (hn : x.SolvesMod a n) (X Y Z : FormalSeries C) : OrderAtLeast (x.defect a X Y Z) n :=
  fun i hi => NatTrans.congr_app (NatTrans.congr_app
    (NatTrans.congr_app (hn i hi) X.obj) Y.obj) Z.obj

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

set_option maxHeartbeats 800000 in
/-- The first possibly nonzero defect satisfies the linearized pentagon `d₃ rₙ = 0`. -/
theorem obstruction_closed (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C))
    (ha : a 0 = unitGauge C) {n : ℕ} (hn : x.SolvesMod a n) :
    d₃ C k (x.obstruction a n) = 0 := by
  funext w u v z
  let W : FormalSeries C := ⟨w⟩
  let X : FormalSeries C := ⟨u⟩
  let Y : FormalSeries C := ⟨v⟩
  let Z : FormalSeries C := ⟨z⟩
  let A := fun U V T => (x.iso U V T).hom
  let b := gaugeSeries a
  have hr : ∀ U V T, OrderAtLeast (AssociatorDefect.error A b U V T) n := x.defect_order a hn
  have h₁ := (hr W X Y).right Z
  have h₂ := (hr W (X ⊗ Y) Z).pre ((W ◁ b.atTensor X Y) ▷ Z)
  have h₃ := (hr X Y Z).left W
  have h₄ := (hr (W ⊗ X) Y Z).pre (b.atTensor W X ▷ Y ▷ Z)
  have he := AssociatorDefect.pentagon_error A b W X Y Z (x.pentagon W X Y Z)
  have hc := congrArg (fun f => coeff f n) he
  simp only [coeff_add, FormalSeries.associator_hom, constant_whiskerRight,
    coeff_constant_comp, (h₁.post _).comp_coeff, h₁.comp_coeff, h₂.comp_coeff,
    (hr W (X ⊗ Y) Z).coeff_comp, h₃.comp_coeff, h₄.comp_coeff,
    (hr (W ⊗ X) Y Z).coeff_comp, (hr W X (Y ⊗ Z)).coeff_comp] at hc
  simp only [coeff_comp_zero, coeff_whiskerRight, coeff_whiskerLeft, A, x.reduces, b,
    gaugeSeries_app, coeff_tensorGauge, ha, unitGauge_atTensor, obj_tensor,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at hc
  simp only [d₃, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero]
  exact hc

/-- Changing one coefficient of a comparison subtracts its coboundary from
the obstruction at that degree. -/
theorem obstruction_sub (x : FormalAssociator C) (a b : ℕ → TwoCochain (𝟭 C))
    (ha : a 0 = unitGauge C) (hb : b 0 = unitGauge C) {n : ℕ} (h : ∀ i < n, b i = a i) :
    x.obstruction b n - x.obstruction a n = -(d₂ (𝟭 C) k (b n - a n)) := by
  have H (X Y : FormalSeries C) : OrderAtLeast (tensor b X Y - tensor a X Y) n := by
    intro i hi
    rw [coeff_sub, coeff_tensorGauge, coeff_tensorGauge, h i hi, sub_self]
  ext u v z
  let X : FormalSeries C := ⟨u⟩
  let Y : FormalSeries C := ⟨v⟩
  let Z : FormalSeries C := ⟨z⟩
  have hL := (H X Y).sub_right Z
  have hR := (H Y Z).left_sub X
  have hLL := hL.comp_sub (H (X ⊗ Y) Z)
  have hRR := hR.comp_sub (H X (Y ⊗ Z))
  change (x.obstruction b n).atTriple u v z - (x.obstruction a n).atTriple u v z =
    -AssociatorCochain.atTriple (d₂ (𝟭 C) k (b n - a n)) u v z
  simp only [obstruction_app, defect, AssociatorDefect.error, TwoCochain.leftTree,
    TwoCochain.rightTree, gaugeSeries_app]
  rw [coeff_sub, coeff_sub, sub_sub_sub_comm, ← coeff_sub, ← Preadditive.sub_comp,
    hLL.comp_coeff, x.reduces, coeff_sub, hL.comp_difference (H (X ⊗ Y) Z),
    ← coeff_sub ((α_ X Y Z).hom ≫ _) _, ← Preadditive.comp_sub, hRR.coeff_comp, coeff_sub,
    hR.comp_difference (H X (Y ⊗ Z)), d₂_identity, neg_sub]
  have wl {P Q R : C} (f g : Q ⟶ R) : P ◁ (f - g) = P ◁ f - P ◁ g := (tensorLeft P).map_sub
  have wr {P Q R : C} (f g : P ⟶ Q) : (f - g) ▷ R = f ▷ R - g ▷ R := (tensorRight R).map_sub
  have sub_app (P Q : C) : (b n - a n).atTensor P Q =
      (b n).atTensor P Q - (a n).atTensor P Q := rfl
  simp only [coeff_whiskerRight, coeff_whiskerLeft, FormalSeries.associator_hom,
    coeff_constant, const, ↓reduceIte, coeff_tensorGauge, ha, hb, obj_tensor, unitGauge_atTensor,
    whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, sub_app, wl, wr]
  rfl

include k in
/-- The degree-`n` mismatch only uses comparison coefficients through degree `n`. -/
theorem obstruction_congr (x : FormalAssociator C) (a b : ℕ → TwoCochain (𝟭 C))
    (ha : a 0 = unitGauge C) (n : ℕ) (h : ∀ i ≤ n, a i = b i) :
    x.obstruction a n = x.obstruction b n := by
  have hb := (h 0 (Nat.zero_le n)).symm.trans ha
  apply sub_eq_zero.mp
  rw [x.obstruction_sub k b a hb ha (fun i hi => h i hi.le), h n le_rfl, sub_self, map_zero,
    neg_zero]

/-- The cohomology class of the first potentially nonzero error. -/
def obstructionClass (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C))
    (ha : a 0 = unitGauge C) {n : ℕ} (hn : x.SolvesMod a n) : H3 C k :=
  classOf₃ C k ⟨x.obstruction a n, x.obstruction_closed k a ha hn⟩

/-- A comparison modulo `tⁿ` lifts modulo `tⁿ⁺¹` iff its obstruction vanishes in `H³`. -/
theorem obstructionClass_eq_zero_iff (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C))
    (ha : a 0 = unitGauge C) {n : ℕ} (hp : 0 < n) (hn : x.SolvesMod a n) :
    x.obstructionClass k a ha hn = 0 ↔
      ∃ b, (∀ i < n, b i = a i) ∧ x.SolvesMod b (n+1) := by
  let r : ThreeCocycles C k := ⟨x.obstruction a n, x.obstruction_closed k a ha hn⟩
  change classOf₃ C k r = classOf₃ C k 0 ↔ _
  rw [classOf₃_eq_iff]
  change (∃ u, d₂ (𝟭 C) k u = x.obstruction a n - 0) ↔ _
  rw [sub_zero]
  constructor
  · rintro ⟨u, hu⟩
    let b (i : ℕ) := if i = n then u + a i else a i
    have hb (i) (hi : i < n) : b i = a i := ite_eq_right hi.ne
    refine ⟨b, hb, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · have he := x.obstruction_sub k a b ha ((hb 0 hp).trans ha) hb
      have hbi : b i - a i = u := by simp [b]
      rw [hbi, hu, sub_eq_iff_eq_add, neg_add_cancel] at he
      exact he
    · rw [← x.obstruction_congr k a b ha i (fun j hj => (hb j (hj.trans_lt hl)).symm)]
      exact hn _ hl
  · rintro ⟨b, hb, h⟩
    refine ⟨b n - a n, ?_⟩
    have he := x.obstruction_sub k a b ha ((hb 0 hp).trans ha) hb
    rw [h n (Nat.lt_succ_self _), zero_sub, neg_inj] at he
    exact he.symm

end DavydovYetter.FormalAssociator
end CatLib
