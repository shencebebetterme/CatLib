/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:40:09 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FunctorDefect
public import CatLib.FusionCategory.Deformation.FunctorSeriesLifting
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Formal rigidity of tensor functors from `H²(F) = 0`

A formal tensorator is a genuine strong monoidal structure in `D⟦t⟧`.
For an approximate monoidal transformation, the first possibly nonzero
coefficient of its tensor defect is a cocycle. Changing that coefficient
of the transformation acts by a coboundary.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FormalSeries
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Monoidal]

/-- The underlying functor with constant series of morphisms. -/
abbrev formalLift := F ⋙ FormalSeries.inclusion D

/-- A formal deformation of the monoidal structure, with fixed underlying functor. -/
structure FormalDeformation where
  /-- Genuine invertible comparison series, satisfying both unit laws and associativity. -/
  core : (formalLift F).CoreMonoidal
  /-- Specialization at `t = 0` recovers the original tensorator. -/
  reduces (X Y : C) : coeff (core.μIso X Y).hom 0 = μ F X Y

namespace FormalDeformation
variable {F}

theorem lift_μ (X Y : C) : μ (formalLift F) X Y = constant (μ F X Y) := by
  simp [formalLift]
  exact Category.id_comp _

/-- A series of natural endomorphisms of `F` acts on its formal lift. -/
def gaugeSeries (a : ℕ → (F ⟶ F)) : formalLift F ⟶ formalLift F where
  app X := ofCoeffs (fun i => (a i).app X)
  naturality := by
    intro X Y f
    ext n
    simp only [formalLift, Functor.comp_map, inclusion_map, coeff_constant_comp,
      coeff_comp_constant]
    exact (a n).naturality f

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D] [F.Monoidal] in
@[simp] theorem coeff_gauge (a : ℕ → (F ⟶ F)) (X : C) (n : ℕ) :
    coeff ((gaugeSeries a).app X) n = (a n).app X := rfl

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D] [F.Monoidal] in
/-- A series beginning with the identity is a natural automorphism. -/
theorem isIso_gauge (a : ℕ → (F ⟶ F)) (ha : a 0 = 𝟙 F) : IsIso (gaugeSeries a) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [isIso_iff_coeff_zero, coeff_gauge, ha, NatTrans.id_app]
  exact inferInstanceAs (IsIso (𝟙 (F.obj X)))

/-- The actual tensor defect from the deformed functor to the constant one. -/
def defect (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) : TwoCochain (formalLift F) :=
  @tensorDefect _ _ _ _ _ _ _ _ _ x.core.toMonoidal inferInstance (gaugeSeries a)

theorem defect_app (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (X Y : C) :
    (x.defect a).atPair X Y =
      (x.core.μIso X Y).hom ≫ (gaugeSeries a).app (X ⊗ Y) -
      ((gaugeSeries a).app X ⊗ₘ (gaugeSeries a).app Y) ≫ μ (formalLift F) X Y := rfl

/-- The degree-`n` coefficient of the defect, a natural two-cochain on `F`. -/
def obstruction (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (n : ℕ) : TwoCochain F where
  app X := {
    app Y := coeff ((x.defect a).atPair X Y) n
    naturality := by
      intro Y Z g
      have h : (formalLift F).obj X ◁ (formalLift F).map g ≫ (x.defect a).atPair X Z =
          (x.defect a).atPair X Y ≫ (formalLift F).map (X ◁ g) :=
        ((x.defect a).app X).naturality g
      simpa only [formalLift, Functor.comp_map, inclusion_map, whiskerLeft_constant,
        coeff_constant_comp, coeff_comp_constant] using! congrArg (fun f => coeff f n) h }
  naturality := by
    intro X Y f
    ext Z
    have h : (formalLift F).map f ▷ (formalLift F).obj Z ≫ (x.defect a).atPair Y Z =
        (x.defect a).atPair X Z ≫ (formalLift F).map (f ▷ Z) :=
      NatTrans.congr_app ((x.defect a).naturality f) Z
    simpa only [formalLift, Functor.comp_map, inclusion_map, constant_whiskerRight,
      coeff_constant_comp, coeff_comp_constant] using! congrArg (fun f => coeff f n) h

@[simp] theorem obstruction_app (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (n : ℕ)
    (X Y : C) : (x.obstruction a n).atPair X Y = coeff ((x.defect a).atPair X Y) n := rfl

/-- Any identity-based change of coordinates works modulo `t`. -/
theorem obstruction_zero (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (ha : a 0 = 𝟙 F) :
    x.obstruction a 0 = 0 := by
  ext X Y
  change (x.obstruction a 0).atPair X Y = 0
  simp only [obstruction_app, defect_app, lift_μ, coeff_sub, coeff_comp_zero, coeff_constant,
    formalLift, Functor.comp_obj, inclusion_obj, obj_tensor, const, ↓reduceIte,
    x.reduces, coeff_gauge, coeff_tensor_zero, ha, NatTrans.id_app, id_tensorHom_id,
    Category.id_comp, Category.comp_id, sub_self]

/-- The formal tensor square holds modulo `tⁿ`. -/
def SolvesMod (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (n : ℕ) : Prop :=
  ∀ i < n, x.obstruction a i = 0

theorem defect_order (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) {n : ℕ}
    (ha : x.SolvesMod a n) (X Y : C) : OrderAtLeast ((x.defect a).atPair X Y) n :=
  fun i hi => NatTrans.congr_app (NatTrans.congr_app (ha i hi) X) Y

variable (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]

/-- If the tensor square holds in all lower degrees, its degree-`n` error is closed. -/
theorem obstruction_closed (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (ha : a 0 = 𝟙 F)
    {n : ℕ} (hn : x.SolvesMod a n) : d₂ F k (x.obstruction a n) = 0 := by
  ext X Y Z
  change (((d₂ F k (x.obstruction a n)).app X).app Y).app Z = 0
  rw [d₂_app, sub_eq_zero]
  let r := x.defect a
  let b := gaugeSeries a
  have he :
      (x.core.μIso X Y).hom ▷ (formalLift F).obj Z ≫ r.atPair (X ⊗ Y) Z ≫
        (formalLift F).map (α_ X Y Z).hom +
      (r.atPair X Y ⊗ₘ b.app Z) ≫ μ (formalLift F) (X ⊗ Y) Z ≫ (formalLift F).map (α_ X Y Z).hom =
      (α_ ((formalLift F).obj X) ((formalLift F).obj Y) ((formalLift F).obj Z)).hom ≫
        (formalLift F).obj X ◁ (x.core.μIso Y Z).hom ≫ r.atPair X (Y ⊗ Z) +
      (α_ ((formalLift F).obj X) ((formalLift F).obj Y) ((formalLift F).obj Z)).hom ≫
        (b.app X ⊗ₘ r.atPair Y Z) ≫ μ (formalLift F) X (Y ⊗ Z) :=
    @tensorDefect_identity _ _ _ _ _ _ _ _ _ x.core.toMonoidal inferInstance inferInstance b X Y Z
  have hr : ∀ U V, OrderAtLeast (r.atPair U V) n := x.defect_order a hn
  rw [← Category.assoc, ← Category.assoc (r.atPair X Y ⊗ₘ b.app Z), lift_μ, lift_μ] at he
  have hc := congrArg (fun f => coeff f n) he
  simp only [coeff_add, formalLift, Functor.comp_map, inclusion_map, associator_hom,
    coeff_constant_comp, coeff_comp_constant, (hr (X ⊗ Y) Z).coeff_comp,
    (hr X (Y ⊗ Z)).coeff_comp, (hr X Y).tensor_coeff, (hr Y Z).coeff_tensor,
    coeff_whiskerLeft, coeff_whiskerRight, x.reduces, b, coeff_gauge, ha, NatTrans.id_app,
    tensorHom_id, id_tensorHom, Functor.comp_obj, inclusion_obj] at hc
  simp only [obstruction_app, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  rw [add_comm, add_comm (_ ≫ _ ≫ F.map _)]
  simpa only [Category.assoc] using! hc.symm

omit [Linear k D] [MonoidalLinear k D] [F.Monoidal] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive D] in
private theorem gauge_difference_order {a b : ℕ → (F ⟶ F)} {n : ℕ}
    (h : ∀ i < n, b i = a i) (X : C) :
    OrderAtLeast ((gaugeSeries b).app X - (gaugeSeries a).app X) n := by
  intro i hi
  rw [coeff_sub, coeff_gauge, coeff_gauge, h i hi, sub_self]

omit [Linear k D] [MonoidalLinear k D] [F.Monoidal] [MonoidalCategory C] in
private theorem tensor_difference {a b : ℕ → (F ⟶ F)} {n : ℕ}
    (h : ∀ i < n, b i = a i) (X Y : C) :
    coeff ((gaugeSeries b).app X ⊗ₘ (gaugeSeries b).app Y) n -
      coeff ((gaugeSeries a).app X ⊗ₘ (gaugeSeries a).app Y) n =
    (((b n).app X - (a n).app X) ⊗ₘ (b 0).app Y) +
      ((a 0).app X ⊗ₘ ((b n).app Y - (a n).app Y)) := by
  rw [← coeff_sub]
  have he : ((gaugeSeries b).app X ⊗ₘ (gaugeSeries b).app Y) -
      ((gaugeSeries a).app X ⊗ₘ (gaugeSeries a).app Y) =
      (((gaugeSeries b).app X - (gaugeSeries a).app X) ⊗ₘ (gaugeSeries b).app Y) +
      ((gaugeSeries a).app X ⊗ₘ ((gaugeSeries b).app Y - (gaugeSeries a).app Y)) := by
    rw [sub_tensorHom, tensorHom_sub, sub_add_sub_cancel]
  rw [he, coeff_add, (gauge_difference_order h X).tensor_coeff,
    (gauge_difference_order h Y).coeff_tensor, coeff_sub, coeff_sub]
  rfl

/-- Changing the degree-`n` gauge by `u` changes the degree-`n` error by `-d₁u`. -/
theorem obstruction_sub (x : FormalDeformation F) (a b : ℕ → (F ⟶ F))
    (ha : a 0 = 𝟙 F) (hb : b 0 = 𝟙 F) {n : ℕ} (h : ∀ i < n, b i = a i) :
    x.obstruction b n - x.obstruction a n = -(d₁ F k (b n - a n)) := by
  ext X Y
  change (x.obstruction b n).atPair X Y - (x.obstruction a n).atPair X Y =
    -(((d₁ F k (b n - a n)).app X).app Y)
  rw [obstruction_app, obstruction_app, defect_app, defect_app, lift_μ, coeff_sub, coeff_sub,
    sub_sub_sub_comm, ← coeff_sub, ← Preadditive.comp_sub,
    (gauge_difference_order h (X ⊗ Y)).coeff_comp, x.reduces, coeff_sub, coeff_gauge, coeff_gauge,
    coeff_comp_constant, coeff_comp_constant, ← Preadditive.sub_comp, tensor_difference h,
    ha, hb, NatTrans.id_app, NatTrans.id_app, d₁_app, NatTrans.app_sub, NatTrans.app_sub,
    NatTrans.app_sub, neg_sub]
  erw [tensorHom_id, id_tensorHom]

include k in
/-- The degree-`n` equation depends only on coefficients through degree `n`. -/
theorem obstruction_congr (x : FormalDeformation F) (a b : ℕ → (F ⟶ F))
    (ha : a 0 = 𝟙 F) (n : ℕ) (h : ∀ i ≤ n, a i = b i) :
    x.obstruction a n = x.obstruction b n := by
  have hb := (h 0 (Nat.zero_le n)).symm.trans ha
  apply sub_eq_zero.mp
  rw [x.obstruction_sub k b a hb ha (fun i hi => h i hi.le), h n le_rfl, sub_self, map_zero,
    neg_zero]

/-- The cohomology class obstructing extension of a gauge modulo `tⁿ` to one
modulo `tⁿ⁺¹`. -/
def obstructionClass (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (ha : a 0 = 𝟙 F)
    {n : ℕ} (hn : x.SolvesMod a n) : H2 F k :=
  classOf F k ⟨x.obstruction a n, x.obstruction_closed k a ha hn⟩

/-- The obstruction vanishes exactly when the gauge extends by one degree.
The witness preserves every previously solved coefficient. -/
theorem obstructionClass_eq_zero_iff (x : FormalDeformation F) (a : ℕ → (F ⟶ F))
    (ha : a 0 = 𝟙 F) {n : ℕ} (hp : 0 < n) (hn : x.SolvesMod a n) :
    x.obstructionClass k a ha hn = 0 ↔
      ∃ b, (∀ i < n, b i = a i) ∧ x.SolvesMod b (n+1) := by
  let t : TwoCocycles F k := ⟨x.obstruction a n, x.obstruction_closed k a ha hn⟩
  change classOf F k t = classOf F k 0 ↔ _
  rw [classOf_eq_iff]
  change (∃ u, d₁ F k u = x.obstruction a n - 0) ↔ _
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

/-- Under `H²(F) = 0`, successive approximation solves the tensor equation
simultaneously in every degree. -/
theorem exists_gauge_series [Subsingleton (H2 F k)] (x : FormalDeformation F) :
    ∃ a : ℕ → (F ⟶ F), a 0 = 𝟙 F ∧ ∀ n, x.obstruction a n = 0 := by
  refine solve x.obstruction (𝟙 F) (x.obstruction_congr k) (x.obstruction_zero _ rfl) ?_
  intro a ha n hn
  have h : x.SolvesMod a (n+1) := fun i hi => hn i (Nat.le_of_lt_succ hi)
  obtain ⟨b, hb, hsol⟩ := (x.obstructionClass_eq_zero_iff k a ha (Nat.succ_pos n) h).mp
    (Subsingleton.elim _ _)
  exact ⟨b, fun i hi => hb i (Nat.lt_succ_of_le hi), hsol _ (Nat.lt_succ_self _)⟩

/-- A genuine monoidal natural isomorphism from a deformation to the constant
tensor structure. The two monoidal structures have the same underlying functor. -/
abbrev Trivializes (x : FormalDeformation F) (e : formalLift F ≅ formalLift F) : Prop :=
  @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom x.core.toLaxMonoidal inferInstance

/-- Formal rigidity of the tensorator. If `H²(F) = 0`, every strong monoidal
lift to `D⟦t⟧` is monoidally isomorphic to the constant lift by an isomorphism
whose specialization at `t = 0` is the identity on `F`. -/
theorem rigidity_of_subsingleton_H2 [Subsingleton (H2 F k)] (x : FormalDeformation F) :
    ∃ e : formalLift F ≅ formalLift F, (∀ X, coeff (e.hom.app X) 0 = 𝟙 (F.obj X)) ∧
      x.Trivializes e := by
  obtain ⟨a, ha, h⟩ := x.exists_gauge_series k
  let := isIso_gauge a ha
  refine ⟨asIso (gaugeSeries a), ?_, ?_⟩
  · intro X
    change (a 0).app X = _
    rw [ha, NatTrans.id_app]
  · refine @isMonoidal_of_tensor _ _ _ _ _ _ _ _ x.core.toLaxMonoidal inferInstance
      (gaugeSeries a) inferInstance ?_
    intro X Y
    apply sub_eq_zero.mp
    change (x.defect a).atPair X Y = 0
    ext n
    exact NatTrans.congr_app (NatTrans.congr_app (h n) X) Y

end FormalDeformation
end CatLib.DavydovYetter
