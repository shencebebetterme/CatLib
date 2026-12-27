/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Universal dinatural families out of `Yᘁ ⊗ V ⊗ Y` and conjugation coends.
-/
public import CatLib.TensorCategory.Center.Averaging.InductionCoend.Properties
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Tensor

@[expose] public section
/-!
# From coends of `Y ↦ Yᘁ ⊗ V ⊗ Y` to conjugation coends

In a monoidal category with right duals a family `i Y : Yᘁ ⊗ V ⊗ Y ⟶ T` gives, by a coevaluation
of `Y`, a family `CentralMonad.bend i Y : V ⊗ Y ⟶ Y ⊗ T`. If `i` is dinatural, this family is
natural, and if `i` is universal among dinatural families, `(T, bend i)` is a conjugation coend:
tensoring with an object on the right preserves the universal property, because the object has a
dual.

* `CentralMonad.bend`, `CentralMonad.bend_natural`: the natural family and its naturality.
* `CentralMonad.conjCoendOfUniversal`: the conjugation coend of a universal dinatural family.
-/

open CategoryTheory MonoidalCategory Limits CatLib.HopfDouble

universe v u

namespace CategoryTheory.ConjCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : C}

/-- Forget stability under tensoring to obtain the universal natural family. -/
noncomputable def toUniversal (K : ConjCoend V) : Universal (tensorLeft V) (𝟭 C) where
  obj := K.T
  part := { app := K.u, naturality := fun _ _ f => K.u_natural f }
  bij W := by
    constructor
    · exact fun f g e => K.hom_ext₀ f g fun X => congr_app e X
    · intro n
      exact ⟨K.desc₀ n.app (fun f => n.naturality f),
        NatTrans.ext (funext fun X => K.u_desc₀ _ _ X)⟩

/-- In a right rigid category the universal family remains universal
after tensoring with any object. -/
noncomputable def ofUniversal [RightRigidCategory C]
    (p : Universal (tensorLeft V) (𝟭 C)) : ConjCoend V where
  T := p.obj
  u := p.part.app
  u_natural f := p.part.naturality f
  hom_ext {A _} g g' h := (p.tensor A).hom_ext fun Z => by
    change (_ ▷ A ≫ _) ≫ Z ◁ g = (_ ▷ A ≫ _) ≫ Z ◁ g'
    rw [Category.assoc, Category.assoc]
    exact h Z
  exists_desc {A W} ν hν := by
    let n : Family (tensorLeft V ⋙ tensorRight A) (𝟭 C) W :=
      { app := ν, naturality := fun _ _ f => hν f }
    exact ⟨(p.tensor A).desc n, fun Z =>
      (Category.assoc _ _ _).symm.trans ((p.tensor A).fac n Z)⟩

end CategoryTheory.ConjCoend

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {V T W : C}

/-- A family `g Y : Yᘁ ⊗ V ⊗ Y ⟶ W` is dinatural in `Y`. -/
def IsDinatural (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), (fᘁ : (Bᘁ : C) ⟶ (Aᘁ : C)) ▷ (V ⊗ A) ≫ g A = (Bᘁ : C) ◁ V ◁ f ≫ g B

/-- The family `V ⊗ Y ⟶ Y ⊗ W` obtained from a family `Yᘁ ⊗ V ⊗ Y ⟶ W` by a coevaluation. -/
def bend (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W) (Y : C) : V ⊗ Y ⟶ Y ⊗ W :=
  tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) W (g Y)

/-- The bent family of a dinatural family is natural. -/
theorem bend_natural {g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W} (hg : IsDinatural g) {A B : C}
    (f : A ⟶ B) : V ◁ f ≫ bend g B = bend g A ≫ f ▷ W := by
  exact (ofCowedge (A := tensorLeft V) (B := 𝟭 C)
    (Cowedge.mk W g (fun _ _ f => hg f))).naturality f

variable (i : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ T)

/-- A composite with the bent family is the transpose of the composite with the family. -/
theorem bend_whiskerRight_comp (Y : C) {A : C} (g : T ⊗ A ⟶ W) :
    bend i Y ▷ A ≫ (α_ Y T A).hom ≫ Y ◁ g =
      tensorLeftHomEquiv ((V ⊗ Y) ⊗ A) Y (Yᘁ : C) W
        ((α_ (Yᘁ : C) (V ⊗ Y) A).inv ≫ i Y ▷ A ≫ g) := by
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- Transposing a morphism out of `(Yᘁ ⊗ V ⊗ Y) ⊗ A` commutes with precomposition. -/
theorem tensorRightHomEquiv_whiskerRight_comp {X X' A : C} (f : X ⟶ X') (g : X' ⊗ A ⟶ W) :
    tensorRightHomEquiv X A (Aᘁ : C) W (f ▷ A ≫ g) =
      f ≫ tensorRightHomEquiv X' A (Aᘁ : C) W g := by
  apply (tensorRightHomEquiv _ A (Aᘁ) _).symm.injective
  rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

/-- The transposes of the bent-back morphisms of a natural family are dinatural. -/
theorem isDinatural_transpose {A : C} (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), (V ◁ f) ▷ A ≫ ν Z' = ν Z ≫ f ▷ W) :
    IsDinatural fun Y : C =>
      tensorRightHomEquiv _ A (Aᘁ : C) W (CenterInduction.bendComp V ν Y (Yᘁ : C)) := by
  intro Y Y' f
  rw [← tensorRightHomEquiv_whiskerRight_comp, ← tensorRightHomEquiv_whiskerRight_comp]
  congr 1
  have h := CenterInduction.bendComp_dinatural V ν hν Y (Yᘁ : C) Y' (Y'ᘁ : C) f
  dsimp only [CenterInduction.dmap] at h
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight,
    Category.id_comp] at h
  exact h

/-- A universal dinatural family `Yᘁ ⊗ V ⊗ Y ⟶ T` in a category with right duals makes `T` a
conjugation coend of `V`. -/
noncomputable def conjCoendOfUniversal (hi : IsDinatural i)
    (huniv : ∀ {W : C} (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W), IsDinatural g →
      ∃! h : T ⟶ W, ∀ Y, i Y ≫ h = g Y) : ConjCoend V := by
  let c : Cowedge (integrand (tensorLeft V) (𝟭 C)) :=
    Cowedge.mk T i (fun _ _ f => hi f)
  have h (d : Cowedge (integrand (tensorLeft V) (𝟭 C))) :=
    huniv d.π (fun _ _ f => Cowedge.condition d f)
  exact ConjCoend.ofUniversal (universalOfColimit c
    (Multicofork.IsColimit.mk _ (fun d => (h d).choose) (fun d => (h d).choose_spec.1)
      (fun d f hf => (h d).choose_spec.2 f hf)))

end CategoryTheory.CentralMonad
