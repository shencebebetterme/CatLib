/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:44:57 +08:00
-/
module

public import CatLib.TensorCategory.Center.AdjointRepresentation
public import CatLib.TensorCategory.Classification

/-! # Endomorphisms of n-variable tensor products -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd.Strands
open CategoryTheory MonoidalCategory Category FusionCenter CentralEnd
open scoped MonoidalCategory CategoryTheory.Prod
set_option maxHeartbeats 700000
attribute [local instance 2000] RightRigidCategory.rightDual
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (P : Presentation C)
set_option quotPrecheck false
local notation "Z" => I.obj (𝟙_ C)
local notation "A" => (I.obj (𝟙_ C)).1
set_option backward.isDefEq.respectTransparency false

/-- Nonempty tuples, indexed by one less than the number of inputs. -/
def Tuple (C : Type u) : ℕ → Type u
  | 0 => C
  | n+1 => Tuple C n × C

instance tupleCategory (C : Type u) [Category.{v} C] : ∀ n, Category.{v} (Tuple C n)
  | 0 => inferInstanceAs (Category.{v} C)
  | n+1 =>
    letI := tupleCategory C n
    inferInstanceAs (Category.{v} (Tuple C n × C))

/-- The left-associated tensor product of m+1 independent variables. -/
def product (C : Type u) [Category.{v} C] [MonoidalCategory C] : ∀ m, Tuple C m ⥤ C
  | 0 => 𝟭 C
  | m+1 => extend (product C m)

def action : ∀ m, Actions (product C m) (tensorPowerObject A (m+1))
  | 0 => {
    ev := fun X => (ρ_ A).hom ▷ X ≫ evaluation a X
    equiv := fun M => (Iso.homCongr (Iso.refl M) (ρ_ A)).trans (families a P M)
    app := by
      intro M f X
      change (families a P M (𝟙 M ≫ f ≫ (ρ_ A).hom)).app X = _
      rw [id_comp,families_app,comp_whiskerRight,assoc]
      rfl }
  | m+1 => appendAction a P (action m)

variable {D : Type*} [Category* D] {T : D ⥤ C} {W : C}

/-- Delete the left unit parameter to pass to ordinary natural endomorphisms. -/
def Actions.endEquiv (h : Actions T W) : (𝟙_ C ⟶ W) ≃ (T ⟶ T) :=
  (h.equiv (𝟙_ C)).trans (Iso.homCongr
    (Functor.isoWhiskerLeft T (MonoidalCategory.leftUnitorNatIso C) ≪≫ T.rightUnitor) (Iso.refl _))

omit [RigidCategory C] in
theorem Actions.endEquiv_app (h : Actions T W) (f : 𝟙_ C ⟶ W) (w : D) :
    (h.endEquiv f).app w = (λ_ (T.obj w)).inv ≫ f ▷ T.obj w ≫ h.ev w := by
  simp only [endEquiv,Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_hom,comp_id,NatTrans.comp_app,
    Iso.trans_inv,h.app]
  change (𝟙 _ ≫ (λ_ (T.obj w)).inv) ≫ _ = _
  rw [id_comp]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Shimizu (6.9) in every positive degree, for the right adjoint model. -/
def tensorEquiv (m : ℕ) :
    (𝟙_ C ⟶ tensorPowerObject A (m+1)) ≃ₗ[k] (product C m ⟶ product C m) where
  toEquiv := (action a P m).endEquiv
  map_add' f g := by
    change (action a P m).endEquiv (f+g) = (action a P m).endEquiv f + (action a P m).endEquiv g
    ext w
    simp only [NatTrans.app_add,Actions.endEquiv_app,MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp,Preadditive.comp_add]
  map_smul' c f := by
    change (action a P m).endEquiv (c • f) = c • (action a P m).endEquiv f
    ext w
    simp only [NatTrans.app_smul,Actions.endEquiv_app,MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp,Linear.comp_smul]

theorem tensorEquiv_app (m : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject A (m+1)) (w : Tuple C m) :
    (tensorEquiv a P k m f).app w =
      (λ_ ((product C m).obj w)).inv ≫ f ▷ (product C m).obj w ≫ (action a P m).ev w :=
  Actions.endEquiv_app _ _ _

end CatLib.CentralEnd.Strands
