/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Braided functors that trivialise a transparent algebra factor through its local modules.
-/
public import CatLib.CategoryTheory.KaroubiMonoidalExtension
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.LocalBridge.Free
public import CatLib.TensorCategory.LocalBridge.Monoidal
public import CatLib.TensorCategory.LocalModule.MonoidalLinear
public import CatLib.FusionCategory.Witt.FullyFaithful

@[expose] public section
open CatLib
/-! # Factorisation of a braided functor through local modules -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj

universe w v v₂ u u₂

namespace CatLib.TensorCategory

namespace FreeMod

section Lift

variable {P : Type u} [Category.{v} P] [MonoidalCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]
  (Φ : P ⥤ M) [Φ.Monoidal] {E : P} (e : Φ.obj E ⟶ 𝟙_ M)

/-- The image of the free module on `W` under `Φ`, with its factor `E` evaluated by `e`. -/
def evalAt (W : P) : Φ.obj (W ⊗ E) ⟶ Φ.obj W :=
  Functor.OplaxMonoidal.δ Φ W E ≫ Φ.obj W ◁ e ≫ (ρ_ (Φ.obj W)).hom

/-- Evaluating the factor `E` after the tensorator. -/
@[reassoc]
theorem μ_evalAt (W : P) :
    Functor.LaxMonoidal.μ Φ W E ≫ evalAt Φ e W = Φ.obj W ◁ e ≫ (ρ_ (Φ.obj W)).hom :=
  Functor.Monoidal.μ_δ_assoc _ _ _ _

/-- Evaluating the factor `E` is natural. -/
@[reassoc]
theorem map_whiskerRight_evalAt {V W : P} (a : V ⟶ W) :
    Φ.map (a ▷ E) ≫ evalAt Φ e W = evalAt Φ e V ≫ Φ.map a := by
  simp only [evalAt, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- Evaluating the factor `E` is compatible with a left factor. -/
@[reassoc]
theorem μ_associator_inv_evalAt (V W : P) :
    Functor.LaxMonoidal.μ Φ V (W ⊗ E) ≫ Φ.map (α_ V W E).inv ≫ evalAt Φ e (V ⊗ W) =
      Φ.obj V ◁ evalAt Φ e W ≫ Functor.LaxMonoidal.μ Φ V W := by
  rw [← cancel_epi (Φ.obj V ◁ Functor.LaxMonoidal.μ Φ W E),
    ← whiskerLeft_comp_assoc, μ_evalAt]
  have h := Functor.LaxMonoidal.associativity_inv_assoc (F := Φ) V W E (evalAt Φ e (V ⊗ W))
  rw [h, μ_evalAt, ← whisker_exchange_assoc, rightUnitor_naturality]
  monoidal

variable [MonObj E] (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)

include he₁ in
/-- The unit of a free module evaluates to the identity. -/
theorem map_unit_evalAt (W : P) : Φ.map (unit E W) ≫ evalAt Φ e W = 𝟙 (Φ.obj W) := by
  have h : Φ.map η[E] ≫ e = Functor.OplaxMonoidal.η Φ := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε Φ), he₁, Functor.Monoidal.ε_η]
  simp only [unit, evalAt, Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← whiskerLeft_comp_assoc, h,
    ← Functor.OplaxMonoidal.right_unitality_assoc, Iso.inv_hom_id]

include he₂ in
/-- Evaluating after the multiplication of the factors `E` is evaluating twice. -/
@[reassoc]
theorem map_act_evalAt (U : P) :
    Φ.map (act E U) ≫ evalAt Φ e U = evalAt Φ e (U ⊗ E) ≫ evalAt Φ e U := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ Φ (U ⊗ E) E),
    ← cancel_epi (Functor.LaxMonoidal.μ Φ U E ▷ Φ.obj E), act, Functor.map_comp, Category.assoc,
    Functor.LaxMonoidal.associativity_assoc, μ_evalAt_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, μ_evalAt, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc, he₂, ← whisker_exchange_assoc,
    rightUnitor_naturality_assoc, μ_evalAt, MonoidalCategory.tensorHom_def']
  monoidal

/-- The functor on free modules induced by a monoidal functor `Φ` and an algebra map
`e : Φ E ⟶ 𝟙`: a morphism `h : V ⟶ W ⊗ E` goes to `Φ h` followed by the evaluation of `E`. -/
def lift : FreeMod E ⥤ M where
  obj V := Φ.obj V.obj
  map {_ W} h := Φ.map h.hom ≫ evalAt Φ e W.obj
  map_id V := map_unit_evalAt Φ e he₁ V.obj
  map_comp {_ W U} f g := by
    simp only [comp_hom, Functor.map_comp, Category.assoc]
    rw [map_act_evalAt Φ e he₂, map_whiskerRight_evalAt_assoc]

/-- The functor on free modules at a morphism. -/
theorem lift_map {V W : FreeMod E} (h : V ⟶ W) :
    (lift Φ e he₁ he₂).map h = Φ.map h.hom ≫ evalAt Φ e W.obj :=
  rfl

/-- The functor on free modules at a morphism of `P` is its image. -/
theorem lift_map_inc {V W : P} (a : V ⟶ W) :
    (lift Φ e he₁ he₂).map (inc a : (of V : FreeMod E) ⟶ of W) = Φ.map a := by
  rw [lift_map, inc_hom, Functor.map_comp, Category.assoc, map_unit_evalAt Φ e he₁,
    Category.comp_id]

/-- The functor on free modules extends `Φ`. -/
def freeLiftIso : free E ⋙ lift Φ e he₁ he₂ ≅ Φ :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    ((Category.comp_id _).trans (lift_map_inc Φ e he₁ he₂ f)).trans (Category.id_comp _).symm

section Linear

variable [Preadditive P] [MonoidalPreadditive P] [Preadditive M] [Φ.Additive]

/-- The lifted functor is additive. -/
instance lift_additive : (lift Φ e he₁ he₂).Additive where
  map_add {V W f g} := by
    simp only [lift_map, add_hom, Functor.map_add, Preadditive.add_comp]
    rfl

omit [Φ.Additive] in
/-- The functor on free modules is linear. -/
theorem lift_linear (k : Type w) [Semiring k] [Linear k P] [MonoidalLinear k P] [Linear k M]
    [Φ.Linear k] : (lift Φ e he₁ he₂).Linear k where
  map_smul f r := by
    simp only [lift_map, smul_hom, Functor.map_smul, Linear.smul_comp]
    rfl

end Linear

end Lift

section LiftMonoidal

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] (Φ : P ⥤ M) [Φ.Monoidal] {E : P}
  (e : Φ.obj E ⟶ 𝟙_ M) [MonObj E] [IsCommMonObj E]
  (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)
  (hs : ∀ V W : P, Functor.LaxMonoidal.μ Φ (V ⊗ E) W ≫ Φ.map (slide E V W) ≫
    evalAt Φ e (V ⊗ W) = evalAt Φ e V ▷ Φ.obj W ≫ Functor.LaxMonoidal.μ Φ V W)

/-- **The functor on free modules is monoidal**, with the structure morphisms of `Φ`, when
evaluating the factor `E` is compatible with a right factor. -/
@[instance_reducible]
def liftMonoidalOfSlide : (lift Φ e he₁ he₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso Φ
      μIso := fun V W => Functor.Monoidal.μIso Φ V.obj W.obj
      μIso_hom_natural_left := fun {V V'} f W => by
        change (Φ.map f.hom ≫ evalAt Φ e V'.obj) ▷ Φ.obj W.obj ≫
            Functor.LaxMonoidal.μ Φ V'.obj W.obj =
          Functor.LaxMonoidal.μ Φ V.obj W.obj ≫
            Φ.map (f.hom ▷ W.obj ≫ slide E V'.obj W.obj) ≫ evalAt Φ e (V'.obj ⊗ W.obj)
        rw [comp_whiskerRight, Category.assoc, ← hs, Functor.map_comp, Category.assoc,
          Functor.LaxMonoidal.μ_natural_left_assoc]
      μIso_hom_natural_right := fun {W W'} V g => by
        change Φ.obj V.obj ◁ (Φ.map g.hom ≫ evalAt Φ e W'.obj) ≫
            Functor.LaxMonoidal.μ Φ V.obj W'.obj =
          Functor.LaxMonoidal.μ Φ V.obj W.obj ≫
            Φ.map (V.obj ◁ g.hom ≫ (α_ V.obj W'.obj E).inv) ≫ evalAt Φ e (V.obj ⊗ W'.obj)
        rw [whiskerLeft_comp, Category.assoc, ← μ_associator_inv_evalAt, Functor.map_comp,
          Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
      associativity := fun V W U => by
        change Functor.LaxMonoidal.μ Φ V.obj W.obj ▷ Φ.obj U.obj ≫
            Functor.LaxMonoidal.μ Φ (V.obj ⊗ W.obj) U.obj ≫
              (lift Φ e he₁ he₂).map (inc (α_ V.obj W.obj U.obj).hom) =
          (α_ (Φ.obj V.obj) (Φ.obj W.obj) (Φ.obj U.obj)).hom ≫
            Φ.obj V.obj ◁ Functor.LaxMonoidal.μ Φ W.obj U.obj ≫
              Functor.LaxMonoidal.μ Φ V.obj (W.obj ⊗ U.obj)
        rw [lift_map_inc]
        exact Functor.LaxMonoidal.associativity ..
      left_unitality := fun V => by
        change (λ_ (Φ.obj V.obj)).hom = Functor.LaxMonoidal.ε Φ ▷ Φ.obj V.obj ≫
          Functor.LaxMonoidal.μ Φ (𝟙_ P) V.obj ≫ (lift Φ e he₁ he₂).map (inc (λ_ V.obj).hom)
        rw [lift_map_inc]
        exact Functor.LaxMonoidal.left_unitality ..
      right_unitality := fun V => by
        change (ρ_ (Φ.obj V.obj)).hom = Φ.obj V.obj ◁ Functor.LaxMonoidal.ε Φ ≫
          Functor.LaxMonoidal.μ Φ V.obj (𝟙_ P) ≫ (lift Φ e he₁ he₂).map (inc (ρ_ V.obj).hom)
        rw [lift_map_inc]
        exact Functor.LaxMonoidal.right_unitality .. }

end LiftMonoidal

section LiftBraided

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]
  (Φ : P ⥤ M) [Φ.Braided] {E : P} (e : Φ.obj E ⟶ 𝟙_ M)

/-- Evaluating the factor `E` is compatible with a right factor. -/
theorem μ_slide_evalAt (V W : P) :
    Functor.LaxMonoidal.μ Φ (V ⊗ E) W ≫ Φ.map (slide E V W) ≫ evalAt Φ e (V ⊗ W) =
      evalAt Φ e V ▷ Φ.obj W ≫ Functor.LaxMonoidal.μ Φ V W := by
  have hb : Functor.LaxMonoidal.μ Φ E W ≫ Φ.map (β_ W E).inv =
      (β_ (Φ.obj W) (Φ.obj E)).inv ≫ Functor.LaxMonoidal.μ Φ W E := by
    rw [← cancel_mono (Φ.map (β_ W E).hom), Category.assoc, Category.assoc,
      Functor.LaxBraided.braided, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Φ.map_id, Category.comp_id]
  rw [← cancel_epi (Functor.LaxMonoidal.μ Φ V E ▷ Φ.obj W), slide, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Functor.LaxMonoidal.associativity_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← whiskerLeft_comp_assoc, hb,
    μ_associator_inv_evalAt, ← whiskerLeft_comp_assoc, Category.assoc, μ_evalAt,
    ← comp_whiskerRight_assoc, μ_evalAt,
    ← BraidedCategory.braiding_inv_naturality_left_assoc, braiding_inv_tensorUnit_right]
  monoidal

variable [MonObj E] [IsCommMonObj E]
  (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)

/-- The functor on free modules of a braided functor is monoidal. -/
@[instance_reducible]
def liftMonoidal : (lift Φ e he₁ he₂).Monoidal :=
  liftMonoidalOfSlide Φ e he₁ he₂ (μ_slide_evalAt Φ e)

end LiftBraided

end FreeMod

variable (k : Type w) [Field k] [IsAlgClosed k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] [AdmitsFusion k P]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [AdmitsFusion k M]
  {E : P} [MonObj E] [IsCommMonObj E] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

end CatLib.TensorCategory
