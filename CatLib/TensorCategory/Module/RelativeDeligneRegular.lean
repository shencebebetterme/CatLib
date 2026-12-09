module

public import CatLib.TensorCategory.Module.RelativeDeligne
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # The regular right unit for the relative Deligne product

The action `(m,x) ↦ m·x` realizes `M ⊠_C C ≃ M`. For a balanced
bifunctor `B`, the extension is `m ↦ B(m,𝟙)`, and its comparison at
`(m,x)` moves `x` across the balancing and then applies the unitor.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [MonoidalRightAction C M]

/-- The right action gives a balanced functor with comparisons `(m·x)·y ≅ m·(xy)`. -/
def regularTensor : BalancedBifunctor C M C M where
  toFunctor := {
    obj p := p.1 ⊙ᵣ p.2
    map f := f.1 ⊙ᵣₘ f.2
    map_id _ := by simp
    map_comp f g := actionHom_comp .. }
  balance m x y := (αᵣ m x y).symm
  naturality f g h := by
    change ((f ⊙ᵣₘ g) ⊙ᵣₘ h) ≫ (αᵣ _ _ _).inv = (αᵣ _ _ _).inv ≫ (f ⊙ᵣₘ (g ⊗ₘ h))
    rw [Iso.comp_inv_eq, Category.assoc, actionAssocIso_hom_naturality, Iso.inv_hom_id_assoc]
  associativity m x y z := by
    change ((αᵣ m x y).hom ⊙ᵣₘ 𝟙 z) ≫ (αᵣ _ _ _).inv ≫ (αᵣ _ _ _).inv =
      (αᵣ _ _ _).inv ≫ (𝟙 m ⊙ᵣₘ (α_ x y z).hom)
    rw [actionHom_id, id_actionHom, Iso.eq_inv_comp]
    apply (cancel_mono (αᵣ m x (y ⊗ z)).hom).mp
    apply (cancel_mono (αᵣ (m ⊙ᵣ x) y z).hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
      (actionHom_associator x y z m).symm
  unit m x := by
    change (αᵣ m (𝟙_ C) x).inv ≫ (𝟙 m ⊙ᵣₘ (λ_ x).hom) = ((ρᵣ[C] m).hom ⊙ᵣₘ 𝟙 x)
    rw [id_actionHom, actionHom_id, actionHom_leftUnitor, Iso.inv_hom_id_assoc]

variable {C M} {E : Type*} [Category* E]

/-- Evaluate the second argument at `𝟙_C`. -/
abbrev atUnit (B : BalancedBifunctor C M C E) : M ⥤ E := Prod.sectL M (𝟙_ C) ⋙ B.toFunctor

/-- The balancing identifies the restriction of `B(-,𝟙)` with the original bifunctor. -/
def regularComparisonApp (B : BalancedBifunctor C M C E) (m : M) (x : C) :
    B.toFunctor.obj (m ⊙ᵣ x, 𝟙_ C) ≅ B.toFunctor.obj (m,x) :=
  B.balance m x (𝟙_ C) ≪≫ B.toFunctor.mapIso ((Iso.refl m).prod (ρ_ x))

@[reassoc] theorem regularComparison_naturality (B : BalancedBifunctor C M C E)
    {m m' : M} {x x' : C} (f : m ⟶ m') (g : x ⟶ x') :
    B.toFunctor.map ((f ⊙ᵣₘ g) ×ₘ 𝟙 (𝟙_ C)) ≫ (regularComparisonApp B m' x').hom =
      (regularComparisonApp B m x).hom ≫ B.toFunctor.map (f ×ₘ g) := by
  dsimp only [regularComparisonApp, Iso.trans_hom, Functor.mapIso_hom]
  rw [reassoc_of% B.naturality f g (𝟙 _), Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  apply CategoryTheory.Prod.hom_ext
  · simp
  · change (g ⊗ₘ 𝟙 _) ≫ (ρ_ x').hom = (ρ_ x).hom ≫ g
    simp

theorem regularComparison_balanced (B : BalancedBifunctor C M C E) (m : M) (x y : C) :
    B.toFunctor.map ((αᵣ m x y).inv ×ₘ 𝟙 (𝟙_ C)) ≫ (regularComparisonApp B m (x ⊗ y)).hom =
      (regularComparisonApp B (m ⊙ᵣ x) y).hom ≫ (B.balance m x y).hom := by
  let F := B.toFunctor
  apply (cancel_epi (F.mapIso ((αᵣ m x y).prod (Iso.refl (𝟙_ C)))).hom).mp
  change F.map ((αᵣ m x y).hom ×ₘ 𝟙 _) ≫ F.map ((αᵣ m x y).inv ×ₘ 𝟙 _) ≫
      (B.balance m (x ⊗ y) _).hom ≫ F.map (𝟙 m ×ₘ (ρ_ (x ⊗ y)).hom) =
    F.map ((αᵣ m x y).hom ×ₘ 𝟙 _) ≫
      ((B.balance (m ⊙ᵣ x) y _).hom ≫ F.map (𝟙 _ ×ₘ (ρ_ y).hom)) ≫ (B.balance m x y).hom
  have nat := B.naturality (𝟙 m) (𝟙 x) (ρ_ y).hom
  simp only [id_actionHom, actionHomRight_id] at nat
  change F.map (𝟙 _ ×ₘ (ρ_ y).hom) ≫ _ = _ ≫ F.map (𝟙 m ×ₘ (𝟙 x ⊗ₘ (ρ_ y).hom)) at nat
  rw [← Category.assoc, ← F.map_comp]
  rw [show ((αᵣ m x y).hom ×ₘ 𝟙 (𝟙_ C)) ≫ ((αᵣ m x y).inv ×ₘ 𝟙 _) = 𝟙 _ by
    apply CategoryTheory.Prod.hom_ext <;> simp, F.map_id, Category.id_comp, Category.assoc, nat]
  have a := B.associativity m x y (𝟙_ C)
  erw [reassoc_of% a]
  rw [← F.map_comp]
  congr 2
  apply CategoryTheory.Prod.hom_ext
  · simp
  · change (ρ_ (x ⊗ y)).hom = (α_ x y _).hom ≫ (𝟙 x ⊗ₘ (ρ_ y).hom)
    simp

/-- Recover a balanced functor from its value at the unit as an isomorphism
of balanced bifunctors, including compatibility with the action associator. -/
def regularComparison (B : BalancedBifunctor C M C E) :
    (regularTensor C M).postcompose B.atUnit ≅ B := by
  let e : ((regularTensor C M).postcompose B.atUnit).toFunctor ≅ B.toFunctor :=
    NatIso.ofComponents (fun p => regularComparisonApp B p.1 p.2)
      (fun f => regularComparison_naturality B f.1 f.2)
  have w (m : M) (x y : C) :
      (((regularTensor C M).postcompose B.atUnit).balance m x y).hom ≫ e.hom.app (m,x ⊗ y) =
        e.hom.app (m ⊙ᵣ x,y) ≫ (B.balance m x y).hom := regularComparison_balanced B m x y
  exact {
    hom := ⟨e.hom, w⟩
    inv := ⟨e.inv, fun m x y => by
      apply (cancel_mono (e.hom.app (m,x ⊗ y))).mp
      rw [Category.assoc]
      erw [Iso.inv_hom_id_app]
      rw [Category.comp_id, Category.assoc, w, Iso.inv_hom_id_app_assoc]⟩
    hom_inv_id := Hom.ext e.hom_inv_id
    inv_hom_id := Hom.ext e.inv_hom_id }

variable (C M E)

/-- Evaluation is inverse to restriction along the action `M × C → M`. -/
def regularEquivalence : (M ⥤ E) ≌ BalancedBifunctor C M C E := by
  let R := (regularTensor C M).restrict E
  let U : BalancedBifunctor C M C E ⥤ (M ⥤ E) := {
    obj B := B.atUnit
    map f := Functor.whiskerLeft (Prod.sectL M (𝟙_ C)) f.hom }
  let unit (F : M ⥤ E) : (R ⋙ U).obj F ≅ F := NatIso.ofComponents
    (fun m => F.mapIso (ρᵣ[C] m)) (by
      intro m n f
      change F.map (f ⊙ᵣₘ 𝟙 _) ≫ F.map _ = F.map _ ≫ F.map f
      rw [actionHom_id, ← F.map_comp, ← F.map_comp]
      exact congrArg F.map (actionUnitIso_hom_naturality (C := C) f).symm)
  refine CategoryTheory.Equivalence.mk R U
    (NatIso.ofComponents (F := R ⋙ U) (G := 𝟭 _) unit ?_).symm
    (NatIso.ofComponents (F := U ⋙ R) (G := 𝟭 _) regularComparison ?_)
  · intro F G f
    ext m
    exact (f.naturality (ρᵣ[C] m).hom).symm
  · intro B D f
    apply Hom.ext
    ext p
    change f.hom.app (p.1 ⊙ᵣ p.2,𝟙_ C) ≫ (D.balance p.1 p.2 (𝟙_ C)).hom ≫
      D.toFunctor.map (𝟙 p.1 ×ₘ (ρ_ p.2).hom) =
        ((B.balance p.1 p.2 (𝟙_ C)).hom ≫ B.toFunctor.map (𝟙 p.1 ×ₘ (ρ_ p.2).hom)) ≫ f.hom.app p
    rw [← Category.assoc, ← f.comm, Category.assoc, Category.assoc, f.hom.naturality]

end CatLib.BalancedBifunctor

namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory Limits
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C]
  [Category* M] [MonoidalRightAction C M] [Abelian C] [Abelian M] [Linear k C] [Linear k M]

/-- For a right-exact bilinear right action, `M` realizes `M ⊠_C C`. The
universal restriction sees all balanced natural transformations. -/
def regularRight (h : rightExactBilinear k M C M (BalancedBifunctor.regularTensor C M).toFunctor) :
    RelativeDeligneTensorProduct (C := C) (M := M) (N := C) (P := M) k where
  tensor := ⟨BalancedBifunctor.regularTensor C M, h⟩
  universal E _ _ _ := by
    let e := BalancedBifunctor.regularEquivalence C M E
    refine {faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩}
    · intro F G a b eq
      apply ObjectProperty.hom_ext
      apply e.functor.map_injective
      have eq' := congrArg ((rightExactBalanced C M C E k).ι.map) eq
      exact eq'
    · intro F G a
      obtain ⟨b,eq⟩ := e.functor.map_surjective a.hom
      exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ eq⟩
    · intro B
      let T : RightExactLinearFunctor k M E := ⟨B.obj.atUnit, B.property.1 (𝟙_ C)⟩
      exact ⟨T, ⟨ObjectProperty.isoMk _ (BalancedBifunctor.regularComparison B.obj)⟩⟩

/-- The tensor product of a rigid linear abelian monoidal category with its
regular module over itself is realized by `(x,y) ↦ x ⊗ y`. -/
def regularSelf [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    RelativeDeligneTensorProduct (C := C) (M := C) (N := C) (P := C) k := by
  apply regularRight
  let T := (BalancedBifunctor.regularTensor C C).toFunctor
  constructor
  · intro Y
    let e : tensorRight Y ≅ Prod.sectL C Y ⋙ T := NatIso.ofComponents (fun X => Iso.refl (X ⊗ Y)) (by
      intro X X' f
      change f ▷ Y ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 Y)
      simp)
    exact ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩
  · intro X
    let e : tensorLeft X ≅ Prod.sectR X C ⋙ T := NatIso.ofComponents (fun Y => Iso.refl (X ⊗ Y)) (by
      intro Y Y' f
      change X ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊗ₘ f)
      simp)
    exact ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩

end CatLib.RelativeDeligneTensorProduct
