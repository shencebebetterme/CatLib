/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Functions on the simple objects read from half-braidings.
-/
public import CatLib.TensorCategory.Center.Averaging.InductionCount
public import CatLib.TensorCategory.Center.FusionPivotal
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# Functions on the simple objects read from half-braidings

An object `w` of the Drinfeld centre with morphisms `i : 𝟙 ⟶ w` and `p : w ⟶ 𝟙` of `C` gives a
natural endomorphism of the identity functor: put in `w` by `i`, carry it across by the
half-braiding and take it out by `p`. Its scalars on the simple objects form a function on the
classes of simple objects, and all functions arise uniquely from the simple summands of the
induction of the unit.

* `CatLib.FusionCategory.ModularExtension.halfBraidingEnd`, `CatLib.FusionCategory.ModularExtension.halfBraidingScalar`: the endomorphism and its
  scalar.
* `CatLib.FusionCategory.ModularExtension.exists_bijective_halfBraidingScalar`: every function, uniquely.
* `CatLib.FusionCategory.ModularExtension.halfBraidingScalar_fermion`: the effect of tensoring with an object whose double
  braiding with `w` is a scalar.
* `CatLib.FusionCategory.ModularExtension.halfBraidingScalar_dual`: duals of `w` and of the simple object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal CatLib.TensorCategory
open CategoryTheory.Semisimple CenterInduction

noncomputable section

universe v u

namespace CatLib.FusionCategory.ModularExtension

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism of `U` given by putting in `w`, carrying it across and taking it out. -/
def halfBraidingEnd (w : Center C) (i : 𝟙_ C ⟶ w.1)
    (p : w.1 ⟶ 𝟙_ C) (U : C) : U ⟶ U :=
  (λ_ U).inv ≫ i ▷ U ≫ (w.2.β U).hom ≫ U ◁ p ≫ (ρ_ U).hom

variable {w : Center C} (i : 𝟙_ C ⟶ w.1)
  (p : w.1 ⟶ 𝟙_ C)

/-- The endomorphism is natural in the object. -/
@[reassoc]
theorem halfBraidingEnd_naturality {U U' : C} (g : U ⟶ U') :
    g ≫ halfBraidingEnd w i p U' = halfBraidingEnd w i p U ≫ g := by
  simp only [halfBraidingEnd, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    HalfBraiding.naturality_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- The endomorphism is natural in `w`. -/
theorem halfBraidingEnd_map {v : Center C} (t : w ⟶ v)
    (q : v.1 ⟶ 𝟙_ C) (U : C) :
    halfBraidingEnd v (i ≫ t.f) q U =
      halfBraidingEnd w i (t.f ≫ q) U := by
  simp only [halfBraidingEnd, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [Center.Hom.comm_assoc]

/-- The component on `b' ⊗ 𝟙 ⊗ b` of the morphism out of the induction of the unit given by
`i`, followed by `p`, is the endomorphism closed by the evaluation. -/
theorem adjComp_comp_eq (U U' : C) [ExactPairing U U'] :
    adjComp (show Center C from w).2 i U U' ≫ p =
      U' ◁ ((λ_ U).hom ≫ halfBraidingEnd w i p U) ≫ ε_ U U' := by
  change (U' ◁ (i ▷ U ≫ (w.2.β U).hom) ≫
      (α_ U' U (w.1)).inv ≫
        ε_ U U' ▷ w.1 ≫
          (λ_ (w.1)).hom) ≫ p = _
  simp only [halfBraidingEnd, Iso.hom_inv_id_assoc]
  calc
    _ = U' ◁ i ▷ U ≫ U' ◁ (w.2.β U).hom ≫
          (α_ U' U (w.1)).inv ≫
            (ε_ U U' ▷ w.1 ≫ 𝟙_ C ◁ p) ≫ (λ_ _).hom := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- A morphism bent around a pairing is recovered by the zigzag. -/
theorem bent_pairing_eq (T T' : C) [ExactPairing T T'] {V : C} (K : V ⟶ T ⊗ V) (q : T ⟶ 𝟙_ C) :
    (λ_ V).inv ≫ (η_ T T' ≫ q ▷ T' ≫ (λ_ T').hom) ▷ V ≫ T' ◁ K ≫ (α_ T' T V).inv ≫
        ε_ T T' ▷ V ≫ (λ_ V).hom = K ≫ q ▷ V ≫ (λ_ V).hom := by
  calc
    _ = 𝟙 _ ⊗≫ η_ T T' ▷ V ⊗≫ (q ▷ (T' ⊗ V) ≫ 𝟙_ C ◁ T' ◁ K) ⊗≫ ε_ T T' ▷ V ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ T T' ▷ V ⊗≫ (T ⊗ T') ◁ K ⊗≫
          (q ▷ ((T' ⊗ T) ⊗ V) ≫ 𝟙_ C ◁ ε_ T T' ▷ V) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ T T' ▷ V ≫ (T ⊗ T') ◁ K) ⊗≫ T ◁ ε_ T T' ▷ V ⊗≫ q ▷ V ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ K ⊗≫ (η_ T T' ▷ T ⊗≫ T ◁ ε_ T T') ▷ V ⊗≫ q ▷ V ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = K ≫ q ▷ V ≫ (λ_ V).hom := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

section Duality

variable (w' : Center C) [ExactPairing w w']

local instance : ExactPairing w.1 w'.1 := CategoryTheory.Center.forgetPairing w w'

/-- The half-braiding of a dual, closed by the evaluation, is the inverse half-braiding closed by
the evaluation. -/
theorem halfBraiding_dual_evaluation (U : C) :
    (w'.2.β U).hom ▷ w.1 ≫ (α_ _ _ _).hom ≫
        U ◁ ε_ (w.1) (w'.1) =
      (α_ _ _ _).hom ≫ w'.1 ◁
          (w.2.β U).inv ≫ (α_ _ _ _).inv ≫
        ε_ (w.1) (w'.1) ▷ U ≫
          (λ_ U).hom ≫ (ρ_ U).inv := by
  let T := w.1
  let T' := w'.1
  have h : ε_ T T' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ T' T U).hom ≫ T' ◁ (w.2.β U).hom ≫ (α_ T' U T).inv ≫
        (w'.2.β U).hom ▷ T ≫ (α_ U T' T).hom) ≫ U ◁ ε_ T T' :=
    Center.Hom.comm (ε_ w w') U
  change _ = (α_ T' U T).hom ≫ T' ◁ (w.2.β U).inv ≫ (α_ T' T U).inv ≫
    ε_ T T' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_inv_hom_assoc]
  rfl

/-- The endomorphism of a dual with the mates of `i` and `p` is the endomorphism given by the
inverse half-braiding. -/
theorem halfBraidingEnd_dual_eq (V : C) :
    halfBraidingEnd w'
        (η_ (w.1) (w'.1) ≫
          p ▷ w'.1 ≫ (λ_ _).hom)
        ((ρ_ _).inv ≫ w'.1 ◁ i ≫
          ε_ (w.1) (w'.1)) V =
      (ρ_ V).inv ≫ V ◁ i ≫ (w.2.β V).inv ≫ p ▷ V ≫ (λ_ V).hom := by
  let T := w.1
  let T' := w'.1
  have h := halfBraiding_dual_evaluation w' (w := w) V
  have e : (w'.2.β V).hom ≫ V ◁ ((ρ_ T').inv ≫ T' ◁ i ≫ ε_ T T') ≫
      (ρ_ V).hom =
      T' ◁ ((ρ_ V).inv ≫ V ◁ i ≫ (w.2.β V).inv) ≫
        (α_ _ _ _).inv ≫ ε_ T T' ▷ V ≫ (λ_ V).hom := by
    calc
      _ = (ρ_ (T' ⊗ V)).inv ≫ ((w'.2.β V).hom ▷ 𝟙_ C ≫ (V ⊗ T') ◁ i) ≫
            (α_ _ _ _).hom ≫ V ◁ ε_ T T' ≫ (ρ_ V).hom := by monoidal
      _ = (ρ_ (T' ⊗ V)).inv ≫ (T' ⊗ V) ◁ i ≫ ((w'.2.β V).hom ▷ T ≫
            (α_ _ _ _).hom ≫ V ◁ ε_ T T') ≫ (ρ_ V).hom := by
        rw [← whisker_exchange]
        simp only [Category.assoc]
        rfl
      _ = _ := by
        rw [h]
        monoidal
  simp only [halfBraidingEnd]
  rw [e]
  exact (bent_pairing_eq T T' ((ρ_ V).inv ≫ V ◁ i ≫ (w.2.β V).inv) p).trans
    (by simp only [Category.assoc])

/-- **Duality.** The endomorphism of a dual of `w` at a dual of `U` is the mate of that of `w`
at `U`. -/
theorem halfBraidingEnd_dual (U U' : C) [ExactPairing U U'] :
    halfBraidingEnd w'
        (η_ (w.1) (w'.1) ≫
          p ▷ w'.1 ≫ (λ_ _).hom)
        ((ρ_ _).inv ≫ w'.1 ◁ i ≫
          ε_ (w.1) (w'.1)) U' =
      rightMate U U' U U' (halfBraidingEnd w i p U) := by
  apply eq_rightMate_of_evaluation
  rw [halfBraidingEnd_dual_eq]
  let T := w.1
  let γ := w.2.β
  have hn := w.2.naturality (ε_ U U')
  have hu : (γ (𝟙_ C)).hom = (ρ_ T).hom ≫ (λ_ T).inv := HalfBraiding.β_unit_hom _
  rw [HalfBraiding.monoidal, hu] at hn
  have key : U' ◁ (γ U).hom ≫ (α_ _ _ _).inv ≫ ε_ U U' ▷ T =
      (α_ _ _ _).inv ≫ (γ U').inv ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ ε_ U U' ≫ (ρ_ T).hom ≫
        (λ_ T).inv := by
    rw [hn]
    simp only [γ, T, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      inv_hom_whiskerRight_assoc]
  symm
  calc
    _ = U' ◁ (λ_ U).inv ≫ U' ◁ i ▷ U ≫ U' ◁ (γ U).hom ≫ (α_ U' U T).inv ≫
          ((U' ⊗ U) ◁ p ≫ ε_ U U' ▷ 𝟙_ C) ≫ (λ_ _).hom := by
      simp only [halfBraidingEnd]; monoidal
    _ = U' ◁ (λ_ U).inv ≫ U' ◁ i ▷ U ≫ (U' ◁ (γ U).hom ≫ (α_ U' U T).inv ≫
          ε_ U U' ▷ T) ≫ 𝟙_ C ◁ p ≫ (λ_ _).hom := by
      rw [whisker_exchange]
      simp only [Category.assoc]
    _ = (((ρ_ U').inv ≫ U' ◁ i ≫ (γ U').inv) ▷ U) ≫ (α_ _ _ _).hom ≫
          (T ◁ ε_ U U' ≫ p ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
      rw [key]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

end Duality

section Parity

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C] [BraidedCategory C]

/-- If `f` has double braiding `s` with `w`, the endomorphism at `f ⊗ U` is `s` times that at
`U`, whiskered by `f`. -/
theorem halfBraidingEnd_tensor_of_monodromy (f U : C) (s : k)
    (hs : (β_ ((Center.ofBraided C).obj f) w).hom ≫
        (β_ w ((Center.ofBraided C).obj f)).hom = s • 𝟙 _) :
    halfBraidingEnd w i p (f ⊗ U) = s • f ◁ halfBraidingEnd w i p U := by
  let T := w.1
  let γ := w.2.β
  have h : (β_ f T).hom ≫ (γ f).hom = s • 𝟙 (f ⊗ T) := by
    have := congrArg (fun g => (Center.forget C).map g) hs
    simp only [Functor.map_comp, Center.forget_map_braiding_hom,
      Center.forget_map_smul, CategoryTheory.Functor.map_id] at this
    exact this
  have hγ : (γ f).hom = s • (β_ f T).inv := by
    rw [← Iso.inv_hom_id_assoc (β_ f T) (γ f).hom, h, Linear.comp_smul, Category.comp_id]
  have hi : i ▷ f ≫ (β_ f T).inv = (λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ i := by
    rw [BraidedCategory.braiding_inv_naturality_left, ← Category.assoc (λ_ f).hom]
    congr 1
    exact braiding_inv_tensorUnit_right f
  have hif : i ▷ f ≫ (γ f).hom = s • ((λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ i) := by
    rw [hγ, Linear.comp_smul, hi]
  calc
    _ = (λ_ (f ⊗ U)).inv ≫ (α_ _ _ _).inv ≫ (i ▷ f ≫ (γ f).hom) ▷ U ≫ (α_ _ _ _).hom ≫
          f ◁ ((γ U).hom ≫ U ◁ p ≫ (ρ_ U).hom) := by
      simp only [halfBraidingEnd]
      rw [HalfBraiding.monoidal]
      monoidal
    _ = _ := by
      rw [hif]
      simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      congr 1
      simp only [halfBraidingEnd]
      monoidal

end Parity

section Scalar

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [AdmitsFusion ℂ C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An endomorphism of a simple object is a unique scalar. -/
theorem existsUnique_eq_smul_id (b : SimpleClass C) (g : b.rep ⟶ b.rep) :
    ∃! z : ℂ, g = z • 𝟙 b.rep := by
  obtain ⟨z, hz⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (AdmitsLocallyFinite.bijective_algebraMap_end ℂ b.rep).2 g
  exact ⟨z, hz, fun z' h => smul_left_injective ℂ (SimpleClass.id_out_ne_zero b) (h.symm.trans hz)⟩

/-- The scalar of `halfBraidingEnd` at a class of simple objects. -/
def halfBraidingScalar (w : Center C) (i : 𝟙_ C ⟶ w.1)
    (p : w.1 ⟶ 𝟙_ C) (b : SimpleClass C) : ℂ :=
  (existsUnique_eq_smul_id b (halfBraidingEnd w i p b.rep)).choose

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The endomorphism is that scalar. -/
theorem halfBraidingEnd_out (b : SimpleClass C) :
    halfBraidingEnd w i p b.rep = halfBraidingScalar w i p b • 𝟙 b.rep :=
  (existsUnique_eq_smul_id b _).choose_spec.1

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The scalar is determined by the endomorphism. -/
theorem halfBraidingScalar_eq {b : SimpleClass C} {z : ℂ}
    (h : halfBraidingEnd w i p b.rep = z • 𝟙 b.rep) : halfBraidingScalar w i p b = z :=
  ((existsUnique_eq_smul_id b _).choose_spec.2 z h).symm

omit [MonoidalLinear ℂ C] in
/-- The scalar is additive in `i`. -/
theorem halfBraidingScalar_add_left (i' : 𝟙_ C ⟶ w.1)
    (b : SimpleClass C) :
    halfBraidingScalar w (i + i') p b =
      halfBraidingScalar w i p b + halfBraidingScalar w i' p b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [add_smul, ← halfBraidingEnd_out, ← halfBraidingEnd_out]
  simp [halfBraidingEnd]

omit [MonoidalLinear ℂ C] in
/-- The scalar is additive in `p`. -/
theorem halfBraidingScalar_add_right (p' : w.1 ⟶ 𝟙_ C)
    (b : SimpleClass C) :
    halfBraidingScalar w i (p + p') b =
      halfBraidingScalar w i p b + halfBraidingScalar w i p' b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [add_smul, ← halfBraidingEnd_out, ← halfBraidingEnd_out]
  simp [halfBraidingEnd]

/-- The scalar is homogeneous in `p`. -/
theorem halfBraidingScalar_smul_right (z : ℂ) (b : SimpleClass C) :
    halfBraidingScalar w i (z • p) b = z * halfBraidingScalar w i p b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [mul_smul, ← halfBraidingEnd_out]
  simp [halfBraidingEnd]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The scalar is natural in `w`. -/
theorem halfBraidingScalar_map {v : Center C} (t : w ⟶ v)
    (q : v.1 ⟶ 𝟙_ C) (b : SimpleClass C) :
    halfBraidingScalar v (i ≫ t.f) q b =
      halfBraidingScalar w i (t.f ≫ q) b :=
  halfBraidingScalar_eq _ _ (by rw [halfBraidingEnd_map, halfBraidingEnd_out])

/-- **Parity.** When `f` has double braiding `s` with `w` and `b'` is the class of `f ⊗ b`, the
scalar at `b'` is `s` times that at `b`. -/
theorem halfBraidingScalar_fermion [BraidedCategory C] {f : C} {s : ℂ}
    (hs : (β_ ((Center.ofBraided C).obj f) w).hom ≫
        (β_ w ((Center.ofBraided C).obj f)).hom = s • 𝟙 _)
    {b b' : SimpleClass C} (e : f ⊗ b.rep ≅ b'.rep) :
    halfBraidingScalar w i p b' = s * halfBraidingScalar w i p b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [← Iso.inv_hom_id_assoc e (halfBraidingEnd w i p b'.rep), halfBraidingEnd_naturality,
    halfBraidingEnd_tensor_of_monodromy i p f b.rep s hs, halfBraidingEnd_out]
  simp [smul_smul]

/-- **Duality.** With the mates of `i` and `p`, a dual of `w` has at the dual class the scalar
of `w`. -/
theorem halfBraidingScalar_dual (w' : Center C) [ExactPairing w w'] (b : SimpleClass C) :
    letI : ExactPairing w.1 w'.1 := CategoryTheory.Center.forgetPairing w w'
    halfBraidingScalar w'
        (η_ (w.1) (w'.1) ≫
          p ▷ w'.1 ≫ (λ_ _).hom)
        ((ρ_ _).inv ≫ w'.1 ◁ i ≫
          ε_ (w.1) (w'.1))
        (SimpleClass.dual ℂ b) = halfBraidingScalar w i p b := by
  letI : ExactPairing w.1 w'.1 := CategoryTheory.Center.forgetPairing w w'
  obtain ⟨q⟩ := SimpleClass.exactPairing_dual ℂ b
  refine halfBraidingScalar_eq _ _ ?_
  rw [halfBraidingEnd_dual i p w' b.rep, halfBraidingEnd_out, rightMate_smul, rightMate_id]

/-- **Every function, uniquely.** The simple summands `w j` of the induction of the unit, with
the restrictions `i j` of the unit of the induction, represent the functions on the simple
classes by the morphisms `w j ⟶ 𝟙`, and every morphism `𝟙 ⟶ v` comes from them. -/
theorem exists_bijective_halfBraidingScalar :
    ∃ (n : ℕ) (w : Fin n → Center C)
      (i : ∀ j, 𝟙_ C ⟶ (w j).1),
      (∀ j, Simple (w j)) ∧
      Function.Bijective (fun (p : ∀ j, (w j).1 ⟶ 𝟙_ C)
        (b : SimpleClass C) => ∑ j, halfBraidingScalar (w j) (i j) (p j) b) ∧
      ∀ (v : Center C) (i' : 𝟙_ C ⟶ v.1),
        ∃ t : ∀ j, w j ⟶ v, i' = ∑ j, i j ≫ (t j).f := by
  classical
  have hZ : AdmitsFusion ℂ (Center C) := Center.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨R⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := C)
  have hC : AdmitsFusion ℂ C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let F := Center.forget C
  let X' : SimpleClass C → C := fun a => (a.rep)ᘁ
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := ℂ) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have h := isSplitSemisimple_out ℂ hC
  obtain ⟨E⟩ := (isSplitSemisimple_out ℂ hZ).decomp (inductionCenter X' (𝟙_ C) h)
  let u := inductionCenterUnit X' (𝟙_ C) h
  let φ : ∀ b : SimpleClass C, X' b ⊗ 𝟙_ C ⊗ b.rep ⟶ 𝟙_ C := fun b =>
    X' b ◁ (λ_ b.rep).hom ≫ ε_ b.rep (X' b)
  have hφ : ∀ b, φ b ≠ 0 := fun b h0 => by
    have hε : ε_ b.rep (X' b) = 0 := by
      rw [← Iso.inv_hom_id_assoc (whiskerLeftIso (X' b) (λ_ b.rep)) (ε_ b.rep (X' b))]
      change _ ≫ φ b = 0
      rw [h0, comp_zero]
    apply SimpleClass.id_out_ne_zero b
    have z := ExactPairing.evaluation_coevaluation b.rep (X' b)
    rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at z
    calc 𝟙 b.rep = (λ_ b.rep).inv ≫ ((λ_ b.rep).hom ≫ (ρ_ b.rep).inv) ≫ (ρ_ b.rep).hom := by simp
      _ = 0 := by rw [← z, zero_comp, comp_zero]
  let J : ∀ b : SimpleClass C, X' b ⊗ 𝟙_ C ⊗ b.rep ⟶
      F.obj (inductionCenter X' (𝟙_ C) h) := fun b => inj _ X' (𝟙_ C) b
  let Ψ : (∀ j, F.obj ((E.idx j).rep) ⟶ 𝟙_ C) → (F.obj (inductionCenter X' (𝟙_ C) h) ⟶ 𝟙_ C) :=
    fun p => ∑ j, F.map (E.π j) ≫ p j
  have hJ : ∀ {Y : Center C} (G : inductionCenter X' (𝟙_ C) h ⟶ Y)
      (q : F.obj Y ⟶ 𝟙_ C) (b : SimpleClass C),
      J b ≫ F.map G ≫ q = halfBraidingScalar Y (u ≫ F.map G) q b • φ b := by
    intro Y G q b
    have hG : F.map G = adjHom X' (𝟙_ C) (show Center C from Y).2 (u ≫ F.map G) :=
      (congrArg Center.Hom.f ((inductionHomEquiv X' h Y).left_inv G)).symm
    have hb : J b ≫ adjHom X' (𝟙_ C) (show Center C from Y).2 (u ≫ F.map G) =
        adjComp (show Center C from Y).2 (u ≫ F.map G) b.rep (X' b) :=
      (congrArg (· ≫ _) (iota_family X' (𝟙_ C) h b).symm).trans (iota_adjHom X' h _ _ _ _)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ q) ((congrArg (J b ≫ ·) hG).trans hb))).trans ?_
    refine (adjComp_comp_eq (w := Y) (u ≫ F.map G) q b.rep (X' b)).trans ?_
    rw [halfBraidingEnd_out, Linear.comp_smul, Category.comp_id,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  have hΨ : ∀ p b, J b ≫ Ψ p =
      (∑ j, halfBraidingScalar _ (u ≫ F.map (E.π j)) (p j) b) • φ b := by
    intro p b
    simp only [Ψ]
    rw [Preadditive.comp_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hJ (E.π j) (p j) b
  have hret : ∀ p j, F.map (E.ι j) ≫ Ψ p = p j := by
    intro p j
    simp only [Ψ]
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [← Category.assoc, ← F.map_comp, E.ι_π]; simp
    · intro l _ hl
      rw [← Category.assoc, ← F.map_comp, E.ι_π_ne j l (Ne.symm hl)]; simp [F]
    · simp
  refine ⟨E.n, fun j => (E.idx j).rep, fun j => u ≫ F.map (E.π j), fun j => inferInstance,
    ⟨fun p p' hp => ?_, fun a => ?_⟩, fun v i' => ?_⟩
  · have : Ψ p = Ψ p' := map_indObj_hom_ext X' (𝟙_ C) (𝟭 C) fun b =>
      ((hΨ p b).trans (congrArg (· • φ b) (congrFun hp b))).trans (hΨ p' b).symm
    funext j
    rw [← hret p j, this, hret]
  · let P : F.obj (inductionCenter X' (𝟙_ C) h) ⟶ 𝟙_ C :=
      (∑ b, prj _ X' (𝟙_ C) b ≫ (a b • φ b) : indObj _ X' (𝟙_ C) ⟶ 𝟙_ C)
    refine ⟨fun j => F.map (E.ι j) ≫ P, funext fun b => ?_⟩
    have hP : Ψ (fun j => F.map (E.ι j) ≫ P) = P := by
      simp only [Ψ, ← Category.assoc, ← F.map_comp]
      rw [← Preadditive.sum_comp, ← F.map_sum, E.total, F.map_id]
      exact Category.id_comp _
    have hb : J b ≫ P = a b • φ b :=
      map_inj_desc X' (𝟙_ C) (𝟭 C) (fun b => a b • φ b) b
    rw [← hP, hΨ] at hb
    exact smul_left_injective ℂ (hφ b) hb
  · obtain ⟨G, hG⟩ := exists_inductionCenter_hom X' (𝟙_ C) h i'
    refine ⟨fun j => E.ι j ≫ G, ?_⟩
    change i' = ∑ j, (u ≫ F.map (E.π j)) ≫ F.map (E.ι j ≫ G)
    simp only [F, Functor.map_comp, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Functor.map_comp]
    rw [← Functor.map_sum, ← Preadditive.sum_comp, E.total, Category.id_comp]
    exact hG.symm

end Scalar

end CatLib.FusionCategory.ModularExtension

end
