/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:19:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeAction

/-! # Tensor coherence for the action on a relative center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace RelativeTranslation
variable (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g


set_option maxHeartbeats 600000 in
/-- A translation is strong monoidal. Its tensorator on a pair of
restrictions is the one making their equivariance multiplicative. -/
def translationCore (g : G) : (T g).CoreMonoidal := by
  apply (dense (γ := γ)).coreMonoidal (T g) (s.u g (𝟙_ (Center C))).symm (s.tensorator g)
  · intro X Y Z
    apply (cancel_mono (s.u g (X ⊗ (Y ⊗ Z))).hom).mp
    simp only [Category.assoc]
    erw [s.map_u g (α_ X Y Z).hom, s.tensorator_u_assoc g (X ⊗ Y) Z,
      s.tensorator_u g X (Y ⊗ Z), whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom,
      s.tensorator_u, s.tensorator_u, ← associator_naturality]
    rfl
  · intro X
    apply (cancel_mono (s.u g X).hom).mp
    simp only [Category.assoc, Iso.symm_hom]
    erw [s.map_u g (λ_ X).hom, s.tensorator_u_assoc g (𝟙_ (Center C)) X,
      whiskerRight_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom, leftUnitor_naturality]
  · intro X
    apply (cancel_mono (s.u g X).hom).mp
    simp only [Category.assoc, Iso.symm_hom]
    erw [s.map_u g (ρ_ X).hom, s.tensorator_u_assoc g X (𝟙_ (Center C)),
      whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id, rightUnitor_naturality]

@[instance_reducible] def monoidal (g : G) : (T g).Monoidal :=
  (s.translationCore g).toMonoidal

@[reassoc] theorem μ_u (g : G) (X Y : Center C) :
    letI := s.monoidal g
    μ (T g) ((J).obj X) ((J).obj Y) ≫ (s.u g (X ⊗ Y)).hom = (s.u g X).hom ⊗ₘ (s.u g Y).hom :=
  s.tensorator_u g X Y

@[reassoc] theorem ε_u (g : G) :
    letI := s.monoidal g
    ε (T g) ≫ (s.u g (𝟙_ (Center C))).hom = 𝟙 _ :=
  (s.u g (𝟙_ (Center C))).inv_hom_id


theorem unit_monoidal :
    letI := s.monoidal (1 : G)
    (oneIso G R).hom.IsMonoidal := by
  let := s.monoidal (1 : G)
  apply (dense (γ := γ)).isMonoidal
  · change ε (T (1 : G)) ≫ (oneIso G R).hom.app ((J).obj (𝟙_ (Center C))) = 𝟙 _
    rw [s.one, s.ε_u]
  · intro X Y
    change _ ≫ (oneIso G R).hom.app ((J).obj (X ⊗ Y)) = _ ≫ 𝟙 _
    rw [s.one, s.one, s.one, s.μ_u, Category.comp_id]

set_option maxHeartbeats 600000 in
theorem product_monoidal (g h : G) :
    letI := s.monoidal
    (mulIso R g h).hom.IsMonoidal := by
  let := s.monoidal
  apply (dense (γ := γ)).isMonoidal
  · let U := 𝟙_ (Center C)
    apply (cancel_mono (s.u (g*h) U).hom).mp
    rw [Category.assoc]
    change (ε (T g) ≫ (T g).map (ε (T h))) ≫ (mulIso R g h).hom.app ((J).obj U) ≫ _ = _
    rw [s.mul, Category.assoc, ← Functor.map_comp_assoc, s.ε_u, CategoryTheory.Functor.map_id,
      Category.id_comp, s.ε_u, s.ε_u]
  · intro X Y
    apply (cancel_mono (s.u (g*h) (X ⊗ Y)).hom).mp
    simp only [Category.assoc, comp_μ, Functor.comp_obj]
    have eq := s.mul g h (X ⊗ Y)
    change (mulIso R g h).hom.app ((J).obj X ⊗ (J).obj Y) ≫ (s.u (g*h) (X ⊗ Y)).hom = _ at eq
    rw [eq, ← Functor.map_comp_assoc, s.μ_u]
    erw [← μ_natural_assoc, s.μ_u, s.μ_u, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      s.mul, s.mul]


include s in
theorem translate_linear (g : G) : (T g).Linear k where
  map_smul {X Y} f a := by
    obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts X
    obtain ⟨W,⟨p⟩⟩ := γ.relativeRetracts Y
    apply (cancel_epi ((T g).map r.r)).mp
    apply (cancel_mono ((T g).map p.i)).mp
    apply (cancel_mono (s.u g W).hom).mp
    rw [Linear.comp_smul, Linear.smul_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Linear.smul_comp, s.move,
      γ.translatedCoefficient_smul, Linear.smul_comp, s.move, Linear.comp_smul]

/-- The translated coefficients determine a coherent tensor action. -/
@[instance_reducible] def tensorAction : TensorGroupAction k G R where
  monoidal := s.monoidal
  mul_monoidal := s.product_monoidal
  one_monoidal := s.unit_monoidal
  linear := s.translate_linear

end RelativeTranslation
end CatLib.FusionGrading
