/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:33:03 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeCrossing
public import CatLib.TensorCategory.Crossed.HexagonDescent

/-!
# The crossed hexagons for relative centers

Map each unrestricted variable into an ordinary central object and
use the homogeneous test formula. The tensorator and multiplication
comparisons reduce the two crossed hexagons to the ordinary ones.
-/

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
local notation "E" => EquivariantObject G R
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "b" => RelativeCenter.exchange (ObjectProperty.ι (γ.component k C 1))
variable {g h : G} {X Y Z X' Y' : RelativeCenter (γ.component k C 1).ι}
    {V W : Center C}

/-- The translated arrow to a generator, with its target identified
by the canonical equivariance. -/
def probe (g : G) (p : Y ⟶ (J).obj V) : (T g).obj Y ⟶ (J).obj V :=
  (T g).map p ≫ (s.u g V).hom

def probeRetract (g : G) (p : Retract Y ((J).obj V)) :
    Retract ((T g).obj Y) ((J).obj V) :=
  (p.map (T g)).trans (Retract.ofIso (s.u g V))

theorem probe_tensor (g : G) (p : Y ⟶ (J).obj V) (q : Z ⟶ (J).obj W) :
    letI := s.tensorAction
    s.probe g (V := V ⊗ W) (p ⊗ₘ q) =
      δ (T g) Y Z ≫ (s.probe g p ⊗ₘ s.probe g q) := by
  let := s.tensorAction
  apply (cancel_epi (μ (T g) Y Z)).mp
  unfold probe
  rw [μ_δ_assoc]
  erw [← μ_natural_assoc, s.μ_u, tensorHom_comp_tensorHom]

omit [Fact γ.NeutralNonzero] in
theorem probe_product (g h : G) (p : Y ⟶ (J).obj V) :
    s.probe (g*h) p = (mulIso R g h).inv.app Y ≫ s.probe g (s.probe h p) := by
  unfold probe
  rw [Functor.map_comp, Category.assoc _ _ (s.u g V).hom, ← s.mul]
  change _ = _ ≫ (T h ⋙ T g).map p ≫ _ ≫ _
  rw [(mulIso R g h).hom.naturality_assoc, Iso.inv_hom_id_app_assoc]

theorem forward (hx : γ.component k C g X.1) (Y Z : R) :
    letI := s.tensorAction
    (α_ X Y Z).hom ≫ (s.cross hx (Y ⊗ Z)).hom ≫ δ (T g) Y Z ▷ X ≫
      (α_ ((T g).obj Y) ((T g).obj Z) X).hom =
    (s.cross hx Y).hom ▷ Z ≫ (α_ ((T g).obj Y) X Z).hom ≫
      (T g).obj Y ◁ (s.cross hx Z).hom := by
  let := s.tensorAction
  obtain ⟨V,⟨p⟩⟩ := γ.relativeRetracts Y
  obtain ⟨W,⟨q⟩⟩ := γ.relativeRetracts Z
  have test := s.cross_map (X := X) hx (V := V ⊗ W) (p.i ⊗ₘ q.i)
  change _ ≫ s.probe g (V := V ⊗ W) (p.i ⊗ₘ q.i) ▷ X = _ at test
  rw [s.probe_tensor] at test
  let i := s.probeRetract g p
  let j := (s.probeRetract g q).map (tensorRight X)
  have : Mono (i.i ⊗ₘ j.i) := mono_of_mono_fac
    (show (i.i ⊗ₘ j.i) ≫ (i.r ⊗ₘ j.r) = 𝟙 _ by rw [tensorHom_comp_tensorHom, i.retract, j.retract, tensorHom_id, id_whiskerRight])
  apply (cancel_mono (i.i ⊗ₘ j.i)).mp
  exact CrossedBraiding.forward_test (s.cross_map hx p.i) (s.cross_map hx q.i) test
    (RelativeCenter.exchange_forward (P).ι X V W)

theorem reverse (hx : γ.component k C g X.1) (hy : γ.component k C h Y.1) (Z : R) :
    (α_ X Y Z).inv ≫ (s.cross (X := X ⊗ Y) (γ.tensor_support hx hy) Z).hom ≫
      (mulIso R g h).inv.app Z ▷ (X ⊗ Y) ≫ (α_ ((T g).obj ((T h).obj Z)) X Y).inv =
    X ◁ (s.cross hy Z).hom ≫ (α_ X ((T h).obj Z) Y).inv ≫ (s.cross hx ((T h).obj Z)).hom ▷ Y := by
  obtain ⟨V,⟨p⟩⟩ := γ.relativeRetracts Z
  have test := s.cross_map (X := X ⊗ Y) (γ.tensor_support hx hy) p.i
  change _ ≫ s.probe (g*h) p.i ▷ (X ⊗ Y) = _ at test
  rw [s.probe_product] at test
  let i := ((s.probeRetract g (s.probeRetract h p)).map (tensorRight X)).map (tensorRight Y)
  apply (cancel_mono i.i).mp
  exact CrossedBraiding.reverse_test (s.cross_map hx (s.probe h p.i)) (s.cross_map hy p.i) test
    (RelativeCenter.exchange_reverse (P).ι X Y V)

end RelativeTranslation
end CatLib.FusionGrading
