/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:18:24 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Maschke
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # The integration functor -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
variable {D : C} (t : 𝟙_ C ⟶ (I.obj D).1)

/-- The element of the central end viewed as a natural transformation. -/
def transform : 𝟭 C ⟶ tensorRight D where
  app X := (λ_ X).inv ≫ (CentralEnd.inductionHomEquiv k a (𝟙_ C) D t).app X
  naturality X Y f := by
    change f ≫ _ = _ ≫ f ▷ D
    rw [leftUnitor_inv_naturality_assoc, assoc]
    exact congrArg ((λ_ _).inv ≫ ·) ((CentralEnd.inductionHomEquiv k a _ D t).naturality f)

theorem transform_app (X : C) :
    (transform k a t).app X = (λ_ X).inv ≫ t ▷ X ≫
      ((I.obj D).2.β X).hom ≫ X ◁ a.counit.app D := by
  simp only [transform, inductionHomEquiv_app]

/-- Move the modular object to the input as in (5.3). -/
def contraction (X : C) : X ⊗ (ᘁD : C) ⟶ X :=
  (tensorRightHomEquiv X (ᘁD) D X).symm ((transform k a t).app X)

theorem contraction_natural {X Y : C} (f : X ⟶ Y) :
    f ▷ (ᘁD : C) ≫ contraction k a t Y = contraction k a t X ≫ f := by
  apply (tensorRightHomEquiv X (ᘁD) D Y).injective
  rw [contraction, ← tensorRightHomEquiv_symm_naturality, Equiv.apply_symm_apply,
    tensorRightHomEquiv_naturality, contraction, Equiv.apply_symm_apply]
  exact (transform k a t).naturality f

/-- The subobject defining integration. -/
abbrev integrated (X : C) := image (contraction k a t X)

abbrev inclusion (X : C) : integrated k a t X ⟶ X := image.ι _

def passage {X Y : C} (f : X ⟶ Y) : integrated k a t X ⟶ integrated k a t Y :=
  image.map (Arrow.homMk' _ _ (contraction_natural k a t f))

@[reassoc] theorem passage_inclusion {X Y : C} (f : X ⟶ Y) :
    passage k a t f ≫ inclusion k a t Y = inclusion k a t X ≫ f :=
  image.map_homMk'_ι _

/-- Definition 5.1. The image subobjects form a subfunctor of the identity. -/
def integration : C ⥤ C where
  obj := integrated k a t
  map := passage k a t
  map_id X := by
    apply (cancel_mono (inclusion k a t X)).mp
    rw [passage_inclusion,comp_id,id_comp]
  map_comp {X Y Z} f g := by
    apply (cancel_mono (inclusion k a t Z)).mp
    rw [passage_inclusion,assoc,passage_inclusion,passage_inclusion_assoc]

instance : (integration k a t).Linear k where
  map_smul {X Y} f r := by
    apply (cancel_mono (inclusion k a t Y)).mp
    change passage k a t (r • f) ≫ _ = (r • passage k a t f) ≫ _
    rw [passage_inclusion, Linear.smul_comp, passage_inclusion, Linear.comp_smul]

def projection (X : C) : X ⟶ integrated k a t X ⊗ D :=
  tensorRightHomEquiv X (ᘁD) D _ (factorThruImage (contraction k a t X))

/-- The factorization (5.5). -/
@[reassoc] theorem projection_inclusion (X : C) :
    projection k a t X ≫ inclusion k a t X ▷ D = (transform k a t).app X := by
  rw [projection, ← tensorRightHomEquiv_naturality, inclusion, image.fac, contraction,
    Equiv.apply_symm_apply]

theorem inclusion_mono (X : C) : Mono (inclusion k a t X ▷ D) := by
  let := (tensorRightAdjunction (ᘁD) D).isRightAdjoint
  exact inferInstanceAs (Mono ((tensorRight D).map (inclusion k a t X)))

theorem projection_natural {X Y : C} (f : X ⟶ Y) :
    f ≫ projection k a t Y = projection k a t X ≫ passage k a t f ▷ D := by
  have := inclusion_mono k a t Y
  apply (cancel_mono (inclusion k a t Y ▷ D)).mp
  rw [assoc, projection_inclusion, assoc, ← comp_whiskerRight, passage_inclusion,
    comp_whiskerRight, projection_inclusion_assoc]
  exact (transform k a t).naturality f


theorem projection_epi (h : IsTensorInvertible D) (X : C) : Epi (projection k a t X) := by
  let := (h.pairing_isIso_of_second (ᘁD)).2
  let := (tensorRightAdjunction D (Dᘁ)).isLeftAdjoint
  let b := factorThruImage (contraction k a t X)
  let : Epi (b ▷ D) := inferInstanceAs (Epi ((tensorRight D).map b))
  change Epi ((ρ_ X).inv ≫ X ◁ η_ (ᘁD) D ≫ (α_ X (ᘁD) D).inv ≫ b ▷ D)
  infer_instance

/-- Elements of the end are precisely natural transformations from the identity. -/
def transformEquiv (D : C) :
    (𝟙_ C ⟶ (I.obj D).1) ≃ₗ[k] (𝟭 C ⟶ tensorRight D) := by
  let e := CentralEnd.inductionHomEquiv k a (𝟙_ C) D
  let w : tensorLeft (𝟙_ C) ≅ 𝟭 C :=
    NatIso.ofComponents (fun X => λ_ X) (fun f => leftUnitor_naturality f)
  exact e.trans (Linear.homCongr k w (Iso.refl _))

theorem transformEquiv_apply : transformEquiv k a D t = transform k a t := by
  ext X
  change ((λ_ X).inv ≫ (CentralEnd.inductionHomEquiv k a _ _ t).app X) ≫ 𝟙 _ = _
  rw [comp_id]
  rfl

end CatLib.FusionCenter.Integrals
