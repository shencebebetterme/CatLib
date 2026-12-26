/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Averaging.LaxHalfBraiding
public import CatLib.TensorCategory.FreeModule.Basic
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-!
# The tensor product of free modules over a central commutative algebra

Let `L` be a commutative algebra of the Drinfeld centre of a monoidal category `M` and write
`L₀` for its underlying algebra of `M`.  The category `CatLib.TensorCategory.FreeMod L₀` of free right
`L₀`-modules is monoidal: the tensor product of objects is that of `M`, and a morphism is
whiskered on the right by an object `W` by moving the factor `L₀` to the right with the
half-braiding `L₀ ⊗ W ⟶ W ⊗ L₀` of `L`.  This is the category `Rep_M(L)` of
Davydov–Müger–Nikshych–Ostrik, on its free objects.

No braiding of `M` is used; the braided case is `CatLib.TensorCategory.FreeModule.Monoidal`.

## Main results

* `CatLib.TensorCategory.CentralMod.monoidalCategory`: the category of free modules is monoidal, and
  `CatLib.TensorCategory.CentralMod.monoidalPreadditive`, `CatLib.TensorCategory.CentralMod.monoidalLinear`.
* `CatLib.TensorCategory.CentralMod.freeMonoidal`: the free module functor is monoidal.
-/

open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj

universe w v u

noncomputable section

namespace CatLib.TensorCategory

namespace CentralMod

open FreeMod Center

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (L : Center M)

/-! ### Moving the algebra to the right -/

/-- Moving the underlying object of `L` to the right past an object `W`, next to an object
`V`, by the half-braiding of `L`. -/
def slide (V W : M) : (V ⊗ L.1) ⊗ W ⟶ (V ⊗ W) ⊗ L.1 :=
  (α_ _ _ _).hom ≫ V ◁ (L.2.β W).hom ≫ (α_ _ _ _).inv

/-- `slide` is natural in its first object. -/
@[reassoc]
theorem whiskerRight_slide {V V' : M} (a : V ⟶ V') (W : M) :
    (a ▷ L.1) ▷ W ≫ slide L V' W =
      slide L V W ≫ (a ▷ W) ▷ L.1 := by
  simp only [slide, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- `slide` is natural in its second object. -/
@[reassoc]
theorem whiskerLeft_slide (V : M) {W W' : M} (g : W ⟶ W') :
    (V ⊗ L.1) ◁ g ≫ slide L V W' =
      slide L V W ≫ (V ◁ g) ▷ L.1 := by
  simp only [slide, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    HalfBraiding.naturality, whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- Moving the algebra past a tensor product. -/
@[reassoc]
theorem slide_tensor (V W U : M) :
    slide L V W ▷ U ≫ slide L (V ⊗ W) U ≫ (α_ V W U).hom ▷ L.1 =
      (α_ _ W U).hom ≫ slide L V (W ⊗ U) := by
  simp only [slide, HalfBraiding.monoidal]
  monoidal

/-- Moving the algebra past the unit object. -/
theorem slide_unit (V : M) :
    slide L V (𝟙_ M) ≫ (ρ_ V).hom ▷ L.1 = (ρ_ _).hom := by
  have h : (L.2.β (𝟙_ M)).hom =
      (ρ_ L.1).hom ≫ (λ_ L.1).inv :=
    HalfBraiding.β_unit_hom (Sigma.snd (show Center M from L))
  simp only [slide, h]
  monoidal

variable [MonObj L]

scoped instance underlyingMonObj : MonObj L.1 := inferInstanceAs (MonObj ((forget M).obj L))

/-- The unit of the algebra commutes with the half-braiding. -/
theorem one_halfBraiding (W : M) :
    η[L.1] ▷ W ≫ (L.2.β W).hom =
      (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ η[L.1] := by
  have h : η[L.1] ▷ W ≫ (L.2.β W).hom =
      ((λ_ W).hom ≫ (ρ_ W).inv) ≫ W ◁ η[L.1] := by
    have e : η[L.1] = (forget M).map η[L] := Category.id_comp _
    rw [e]
    exact Center.Hom.comm η[L] W
  exact h.trans (Category.assoc _ _ _)

/-- The multiplication of the algebra commutes with the half-braidings. -/
theorem mul_halfBraiding (W : M) :
    μ[L.1] ▷ W ≫ (L.2.β W).hom =
      (α_ _ _ _).hom ≫ L.1 ◁ (L.2.β W).hom ≫ (α_ _ _ _).inv ≫
        (L.2.β W).hom ▷ L.1 ≫ (α_ _ _ _).hom ≫
          W ◁ μ[L.1] := by
  have h : μ[L.1] ▷ W ≫ (L.2.β W).hom =
      ((α_ _ _ _).hom ≫ L.1 ◁ (L.2.β W).hom ≫ (α_ _ _ _).inv ≫
        (L.2.β W).hom ▷ L.1 ≫ (α_ _ _ _).hom) ≫
          W ◁ μ[L.1] := by
    have e : μ[L.1] = (forget M).map μ[L] := Category.id_comp _
    rw [e]
    exact Center.Hom.comm μ[L] W
  simpa only [Category.assoc] using h

/-- Whiskering the unit of a free module on the right and moving the algebra is the unit of
the tensor product. -/
theorem unit_whiskerRight_slide (V W : M) :
    FreeMod.unit L.1 V ▷ W ≫ slide L V W =
      FreeMod.unit L.1 (V ⊗ W) := by
  have h : FreeMod.unit L.1 V ▷ W ≫ slide L V W =
      (ρ_ V).inv ▷ W ≫ (α_ V (𝟙_ M) W).hom ≫
      V ◁ (η[L.1] ▷ W ≫ (L.2.β W).hom) ≫ (α_ V W _).inv := by
    simp only [FreeMod.unit, slide]
    monoidal
  rw [h, one_halfBraiding]
  simp only [FreeMod.unit]
  monoidal

/-- Whiskering the action on the right and moving the algebra is moving both factors and
acting on the tensor product. -/
theorem act_whiskerRight_slide (V W : M) :
    act L.1 V ▷ W ≫ slide L V W =
      slide L (V ⊗ L.1) W ≫ slide L V W ▷ L.1 ≫
        act L.1 (V ⊗ W) := by
  have h : act L.1 V ▷ W ≫ slide L V W =
      (α_ V _ _).hom ▷ W ≫ (α_ V _ W).hom ≫
      V ◁ (μ[L.1] ▷ W ≫ (L.2.β W).hom) ≫ (α_ V W _).inv := by
    simp only [act, slide]
    monoidal
  rw [h, mul_halfBraiding]
  simp only [act, slide]
  monoidal

/-! ### The tensor product -/

/-- The tensor product of free modules: that of `M` on the generating objects; a morphism is
whiskered on the right by moving its factor `L₀` to the right. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (FreeMod L.1) where
  tensorObj V W := of (V.obj ⊗ W.obj)
  whiskerLeft V {_ W'} g := ⟨V.obj ◁ g.hom ≫ (α_ V.obj W'.obj _).inv⟩
  whiskerRight {_ V'} f W := ⟨f.hom ▷ W.obj ≫ slide L V'.obj W.obj⟩
  tensorHom {V V' W W'} f g :=
    (⟨f.hom ▷ W.obj ≫ slide L V'.obj W.obj⟩ :
        (of (V.obj ⊗ W.obj) : FreeMod L.1) ⟶ of (V'.obj ⊗ W.obj)) ≫
      (⟨V'.obj ◁ g.hom ≫ (α_ V'.obj W'.obj _).inv⟩ :
        (of (V'.obj ⊗ W.obj) : FreeMod L.1) ⟶ of (V'.obj ⊗ W'.obj))
  tensorUnit := of (𝟙_ M)
  associator V W U := incIso (α_ V.obj W.obj U.obj)
  leftUnitor V := incIso (λ_ V.obj)
  rightUnitor V := incIso (ρ_ V.obj)

variable {L}

/-- The tensor product of free modules is the free module on the tensor product. -/
@[simp] theorem tensorObj_obj (V W : FreeMod L.1) :
    (V ⊗ W).obj = V.obj ⊗ W.obj := rfl

/-- The unit of the tensor product of free modules is the free module on the unit. -/
@[simp] theorem tensorUnit_obj : (𝟙_ (FreeMod L.1)).obj = 𝟙_ M := rfl

/-- A morphism of free modules whiskered on the left. -/
theorem whiskerLeft_hom (V : FreeMod L.1) {W W' : FreeMod L.1}
    (g : W ⟶ W') : (V ◁ g).hom = V.obj ◁ g.hom ≫ (α_ V.obj W'.obj _).inv := rfl

/-- A morphism of free modules whiskered on the right. -/
theorem whiskerRight_hom {V V' : FreeMod L.1} (f : V ⟶ V')
    (W : FreeMod L.1) :
    (f ▷ W).hom = f.hom ▷ W.obj ≫ slide L V'.obj W.obj := rfl

/-- The tensor product of two morphisms of free modules. -/
theorem tensorHom_eq {V V' W W' : FreeMod L.1} (f : V ⟶ V') (g : W ⟶ W') :
    f ⊗ₘ g = f ▷ W ≫ V' ◁ g := rfl

/-- The associator of free modules is given by that of `M`. -/
theorem associator_eq (V W U : FreeMod L.1) :
    α_ V W U = incIso (α_ V.obj W.obj U.obj) := rfl

/-- The left unitor of free modules is given by that of `M`. -/
theorem leftUnitor_eq (V : FreeMod L.1) : λ_ V = incIso (λ_ V.obj) := rfl

/-- The right unitor of free modules is given by that of `M`. -/
theorem rightUnitor_eq (V : FreeMod L.1) : ρ_ V = incIso (ρ_ V.obj) := rfl

/-! ### Whiskering -/

/-- Whiskering on the left sends the morphism of a morphism of `M` to that of the whiskered
morphism. -/
theorem whiskerLeft_inc (V : FreeMod L.1) {W W' : FreeMod L.1}
    (a : W.obj ⟶ W'.obj) : V ◁ (inc a : W ⟶ W') = (inc (V.obj ◁ a) : V ⊗ W ⟶ V ⊗ W') := by
  ext
  rw [whiskerLeft_hom, inc_hom, inc_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    FreeMod.whiskerLeft_unit]

/-- Whiskering on the right sends the morphism of a morphism of `M` to that of the whiskered
morphism. -/
theorem inc_whiskerRight {V V' : FreeMod L.1} (a : V.obj ⟶ V'.obj)
    (W : FreeMod L.1) :
    (inc a : V ⟶ V') ▷ W = (inc (a ▷ W.obj) : V ⊗ W ⟶ V' ⊗ W) := by
  ext
  rw [whiskerRight_hom, inc_hom, inc_hom, MonoidalCategory.comp_whiskerRight, Category.assoc,
    unit_whiskerRight_slide]

/-- Whiskering on the left is compatible with composition. -/
theorem whiskerLeft_comp' (V : FreeMod L.1)
    {W W' W'' : FreeMod L.1} (g : W ⟶ W') (g' : W' ⟶ W'') :
    V ◁ (g ≫ g') = V ◁ g ≫ V ◁ g' := by
  ext
  simp only [whiskerLeft_hom, comp_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.comp_whiskerRight, tensorObj_obj]
  rw [FreeMod.whiskerLeft_act, associator_inv_naturality_middle_assoc]

/-- Whiskering on the right is compatible with composition. -/
theorem comp_whiskerRight' {V V' V'' : FreeMod L.1} (f : V ⟶ V')
    (f' : V' ⟶ V'') (W : FreeMod L.1) : (f ≫ f') ▷ W = f ▷ W ≫ f' ▷ W := by
  ext
  simp only [whiskerRight_hom, comp_hom, MonoidalCategory.comp_whiskerRight, Category.assoc,
    tensorObj_obj]
  rw [act_whiskerRight_slide, whiskerRight_slide_assoc]

/-- Whiskering the identity on the left. -/
theorem whiskerLeft_id' (V W : FreeMod L.1) : V ◁ 𝟙 W = 𝟙 (V ⊗ W) := by
  ext
  rw [whiskerLeft_hom, id_hom, FreeMod.whiskerLeft_unit]
  rfl

/-- Whiskering the identity on the right. -/
theorem id_whiskerRight' (V W : FreeMod L.1) : 𝟙 V ▷ W = 𝟙 (V ⊗ W) := by
  ext
  rw [whiskerRight_hom, id_hom, unit_whiskerRight_slide]
  rfl

/-! ### Naturality of the associator and of the unitors -/

/-- The associator is natural in its first object. -/
@[reassoc]
theorem associator_naturality_left' {V V' : FreeMod L.1} (f : V ⟶ V')
    (W U : FreeMod L.1) :
    f ▷ W ▷ U ≫ (α_ V' W U).hom = (α_ V W U).hom ≫ f ▷ (W ⊗ U) := by
  ext
  simp only [associator_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerRight_hom,
    MonoidalCategory.comp_whiskerRight, tensorObj_obj, Category.assoc]
  rw [slide_tensor, associator_naturality_left_assoc]

/-- The associator is natural in its second object. -/
@[reassoc]
theorem associator_naturality_middle' (V : FreeMod L.1)
    {W W' : FreeMod L.1} (g : W ⟶ W') (U : FreeMod L.1) :
    (V ◁ g) ▷ U ≫ (α_ V W' U).hom = (α_ V W U).hom ≫ V ◁ g ▷ U := by
  ext
  simp only [associator_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerRight_hom,
    whiskerLeft_hom, tensorObj_obj, slide]
  monoidal

/-- The associator is natural in its third object. -/
theorem associator_naturality_right' (V W : FreeMod L.1)
    {U U' : FreeMod L.1} (h : U ⟶ U') :
    (V ⊗ W) ◁ h ≫ (α_ V W U').hom = (α_ V W U).hom ≫ V ◁ W ◁ h := by
  ext
  simp only [associator_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerLeft_hom,
    tensorObj_obj]
  monoidal

/-- The left unitor is natural. -/
theorem leftUnitor_naturality' {V W : FreeMod L.1} (f : V ⟶ W) :
    𝟙_ (FreeMod L.1) ◁ f ≫ (λ_ W).hom = (λ_ V).hom ≫ f := by
  ext
  simp only [leftUnitor_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerLeft_hom,
    tensorUnit_obj]
  monoidal

/-- The right unitor is natural. -/
theorem rightUnitor_naturality' {V W : FreeMod L.1} (f : V ⟶ W) :
    f ▷ 𝟙_ (FreeMod L.1) ≫ (ρ_ W).hom = (ρ_ V).hom ≫ f := by
  ext
  simp only [rightUnitor_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerRight_hom,
    tensorUnit_obj, Category.assoc]
  rw [slide_unit, rightUnitor_naturality]

/-! ### The monoidal structure -/

variable [IsCommMonObj L]

/-- The half-braiding of a commutative central algebra with itself, followed by the
multiplication, is the multiplication. -/
theorem halfBraiding_self_mul :
    (L.2.β L.1).hom ≫ μ[L.1] = μ[L.1] := by
  have e : μ[L.1] = (forget M).map μ[L] := Category.id_comp _
  rw [e]
  exact ((forget M).map_comp (β_ L L).hom μ[L]).symm.trans
    (congrArg (forget M).map (IsCommMonObj.mul_comm L))

/-- Moving the algebra past a product with a last factor `L₀`, and acting: the two factors
may be exchanged, as the algebra is commutative. -/
theorem slide_tensor_self_act (V W : M) :
    slide L V (W ⊗ L.1) ≫ (α_ V W _).inv ▷ L.1 ≫
        act L.1 (V ⊗ W) =
      (α_ _ W _).inv ≫ slide L V W ▷ L.1 ≫
        act L.1 (V ⊗ W) := by
  have h : slide L V (W ⊗ L.1) ≫ (α_ V W _).inv ▷ L.1 ≫
        act L.1 (V ⊗ W) =
      (α_ _ W _).inv ≫ slide L V W ▷ L.1 ≫
        (α_ (V ⊗ W) _ _).hom ≫
        (V ⊗ W) ◁ ((L.2.β L.1).hom ≫ μ[L.1]) := by
    simp only [slide, act, HalfBraiding.monoidal]
    monoidal
  rw [h, halfBraiding_self_mul]
  rfl

/-- The two whiskerings commute. -/
@[reassoc]
theorem whisker_exchange' {V V' W W' : FreeMod L.1} (f : V ⟶ V') (g : W ⟶ W') :
    V ◁ g ≫ f ▷ W' = f ▷ W ≫ V' ◁ g := by
  ext
  simp only [whiskerRight_hom, whiskerLeft_hom, comp_hom, MonoidalCategory.comp_whiskerRight,
    tensorObj_obj, Category.assoc]
  rw [← whiskerLeft_slide_assoc, slide_tensor_self_act,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

/-- The category of free modules over a commutative algebra of the Drinfeld centre is
monoidal. -/
instance monoidalCategory : MonoidalCategory (FreeMod L.1) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id V W := by
    rw [tensorHom_eq, id_whiskerRight', whiskerLeft_id', Category.comp_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [whisker_exchange'_assoc]
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality f₁ f₂ f₃ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [associator_naturality_right', associator_naturality_middle'_assoc,
      associator_naturality_left'_assoc]
  leftUnitor_naturality := leftUnitor_naturality'
  rightUnitor_naturality := rightUnitor_naturality'
  pentagon V W U X := by
    simp only [associator_eq, incIso_hom, inc_whiskerRight, whiskerLeft_inc, ← inc_comp]
    exact congrArg _ (MonoidalCategory.pentagon V.obj W.obj U.obj X.obj)
  triangle V W := by
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, incIso_hom, inc_whiskerRight,
      whiskerLeft_inc, ← inc_comp]
    exact congrArg _ (MonoidalCategory.triangle V.obj W.obj)

section Preadditive

variable [Preadditive M] [MonoidalPreadditive M]

/-- The tensor product of free modules is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (FreeMod L.1) where
  whiskerLeft_zero := by
    intros
    ext
    simp [whiskerLeft_hom]
  zero_whiskerRight := by
    intros
    ext
    simp [whiskerRight_hom]
  whiskerLeft_add := by
    intros
    ext
    simp [whiskerLeft_hom]
  add_whiskerRight := by
    intros
    ext
    simp [whiskerRight_hom]

/-- The tensor product of free modules over an algebra of a linear monoidal category is linear
in each variable. -/
instance monoidalLinear (k : Type w) [Semiring k] [Linear k M] [MonoidalLinear k M] :
    MonoidalLinear k (FreeMod L.1) where
  whiskerLeft_smul := by
    intros
    ext
    simp [whiskerLeft_hom]
  smul_whiskerRight := by
    intros
    ext
    simp [whiskerRight_hom]

end Preadditive

variable (L) in
/-- The free module functor is monoidal, with identity structure morphisms. -/
instance freeMonoidal : (free L.1).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' =>
        (Category.comp_id _).trans ((inc_whiskerRight f (of X')).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X' f =>
        (Category.comp_id _).trans ((whiskerLeft_inc (of X') f).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        change 𝟙 (of X ⊗ of Y : FreeMod L.1) ▷ of Z ≫ 𝟙 _ ≫ inc (α_ X Y Z).hom =
          (α_ (of X : FreeMod L.1) (of Y) (of Z)).hom ≫
            of X ◁ 𝟙 (of Y ⊗ of Z) ≫ 𝟙 _
        rw [id_whiskerRight', whiskerLeft_id', Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
        rfl
      left_unitality := fun X => by
        change (λ_ (of X : FreeMod L.1)).hom =
          𝟙 (𝟙_ (FreeMod L.1)) ▷ of X ≫ 𝟙 _ ≫ inc (λ_ X).hom
        rw [id_whiskerRight', Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        change (ρ_ (of X : FreeMod L.1)).hom =
          of X ◁ 𝟙 (𝟙_ (FreeMod L.1)) ≫ 𝟙 _ ≫ inc (ρ_ X).hom
        rw [whiskerLeft_id', Category.id_comp, Category.id_comp]
        rfl }

/-- The tensorator of the free module functor is the identity. -/
theorem free_μ (V W : M) :
    Functor.LaxMonoidal.μ (free L.1) V W = 𝟙 _ := rfl

/-- The unit morphism of the free module functor is the identity. -/
theorem free_ε : Functor.LaxMonoidal.ε (free L.1) = 𝟙 _ := rfl

end CentralMod

end CatLib.TensorCategory

end
