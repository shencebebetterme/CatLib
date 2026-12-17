/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:35:51 +08:00
-/
module

public import CatLib.FusionCategory.Morita.InverseDual
public import CatLib.TensorCategory.Module.CentralTranslationComparison
public import CatLib.CategoryTheory.Monoidal.ReflectTransformation
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-!
# Recognition of the central transport of an invertible bimodule

The two ways of reaching `Z(C*_M)` are the left central action `J` and
transport along the right action equivalence `R : Dᴹᵒᵖ ⥤ C*_M`. A comparison
`J ≅ F ⋙ Z(R)` is precisely a comparison of the two central translations
on the bimodule. Full faithfulness of `Z(R)` then gives uniqueness of `F`
up to monoidal natural isomorphism.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralTranslationComparison
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteSemisimpleBimoduleCategory.linearModule

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
    [M.rightActionDual.IsEquivalence] {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal]
local instance (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) := (M.leftBy X).1
local notation "J" => DualModuleCategory.centerAction C M.carrier k
local notation "R" => M.rightActionDual
local notation "K" => FusionCenter.mapEquivalence R
local notation "B" => DualModuleCategory C M.carrier k

/-- Evaluation forgets the two lineators and evaluates a dual map on `m`. -/
abbrev eval {P Q : B} (f : P ⟶ Q) (m : M.carrier) :
    P.unmop.obj.toFunctor.obj m ⟶ Q.unmop.obj.toFunctor.obj m :=
  f.unmop.hom.hom.app m

/-- The half-braiding of `Z(R)(W)` on a translation `R(Y)` is exactly the
crossing of `W` and `Y` acting on the module object. -/
theorem rightCrossing (W : Center Dᴹᵒᵖ) (Y : Dᴹᵒᵖ) (m : M.carrier) :
    eval M (((K).obj W).2.β ((R).obj Y)).hom m = (centralActionIso W Y m).hom := by
  change eval M ((RelativeCenter.extendedCrossing R
    (RelativeHalfBraiding.ofTensorFunctor R W)).hom.app ((R).obj Y)) m = _
  rw [RelativeCenter.extendedCrossing_image]
  rfl

/-- The two action equations are precisely the two equivariance squares
for a central morphism in the module dual. -/
theorem right_square (Z : Center C) (W : Center Dᴹᵒᵖ) (a : ((J).obj Z).1 ⟶ ((K).obj W).1)
    (Y : Dᴹᵒᵖ) (m : M.carrier) :
    eval M (a ▷ (R).obj Y ≫ (((K).obj W).2.β ((R).obj Y)).hom) m =
      eval M a (Y ⊙ₗ m) ≫ (centralActionIso W Y m).hom := by
  rw [← rightCrossing M W Y m]
  rfl

/-- The component formula for the tensor constraint in the two center functors. -/
theorem tensor_iff (t : J ⟶ F ⋙ K) (Z W : Center C) :
    μ J Z W ≫ t.app (Z ⊗ W) = (t.app Z ⊗ₘ t.app W) ≫ μ (F ⋙ K) Z W ↔
    ∀ m : M.carrier, (αₗ Z.1 W.1 m).inv ≫ eval M (t.app (Z ⊗ W)).f m =
      Z.1 ⊴ₗ eval M (t.app W).f m ≫ eval M (t.app Z).f ((F.obj W).1 ⊙ₗ m) ≫
        (αₗ (F.obj Z).1 (F.obj W).1 m).inv ≫ (μ F Z W).f ⊵ₗ m := by
  rw [tensorHom_def']
  have h (m : M.carrier) :
      eval M (((J).obj Z ◁ t.app W ≫ t.app Z ▷ (F ⋙ K).obj W) ≫ μ (F ⋙ K) Z W).f m =
        Z.1 ⊴ₗ eval M (t.app W).f m ≫ eval M (t.app Z).f ((F.obj W).1 ⊙ₗ m) ≫
          (αₗ (F.obj Z).1 (F.obj W).1 m).inv ≫ (μ F Z W).f ⊵ₗ m := by
    change (_ ≫ _) ≫ (𝟙 _ ≫ _) ≫ _ = _
    rw [Category.id_comp, Category.assoc]
    rfl
  constructor
  · intro w m
    rw [← h, ← w]
    rfl
  · intro w
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (w m).trans (h m).symm

/-- Evaluation of a morphism in `Z(C*_M)` at `m`. -/
abbrev evalCenter (m : M.carrier) {P Q : Center B} (f : P ⟶ Q) := eval M f.f m

section FromCenter
variable (i : DualModuleCategory.centerAction C M.carrier k ≅
    F ⋙ FusionCenter.mapEquivalence M.rightActionDual)

/-- Evaluate a center comparison at a module object. -/
def atModule (Z : Center C) (m : M.carrier) : Z.1 ⊙ₗ m ≅ (F.obj Z).1 ⊙ₗ m where
  hom := eval M (i.hom.app Z).f m
  inv := eval M (i.inv.app Z).f m
  hom_inv_id := congrArg (evalCenter M m) (i.hom_inv_id_app Z)
  inv_hom_id := congrArg (evalCenter M m) (i.inv_hom_id_app Z)

/-- A monoidal comparison in the center induces a coherent identification of
the two central actions on every module object. -/
def ofCenter (hi : i.hom.IsMonoidal) : CentralTranslationComparison M.carrier F where
  iso := atModule M i
  naturality Z {_ _} f := (i.hom.app Z).f.unmop.hom.hom.naturality f
  naturality_center f m := congrArg (evalCenter M m) (i.hom.naturality f)
  left Z X m := by
    have h := (i.hom.app Z).f.unmop.hom.comm X m
    exact (Iso.inv_comp_eq (centralActionIso Z X m)).mp h
  right Z Y m := by
    rw [show (atModule M i Z (Y ⊙ₗ m)).hom = eval M (i.hom.app Z).f (Y ⊙ₗ m) from rfl,
      ← right_square M Z (F.obj Z) (i.hom.app Z).f Y m]
    exact congrArg (fun t => eval M t m) ((i.hom.app Z).comm ((R).obj Y))
  tensor Z W := (tensor_iff M i.hom Z W).mp (hi.tensor Z W)

end FromCenter

section ToCenter
variable (e : CentralTranslationComparison M.carrier F)

/-- The comparison of the left module endofunctors underlying the two
central translations. -/
def dualIso (Z : Center C) : ((J).obj Z).1 ≅ ((K).obj (F.obj Z)).1 := by
  let A := ModuleFunctor.centralTranslation (M := M.carrier) Z
  let H := M.bimodule.rightTranslations.obj (F.obj Z).1.unmop
  let t : A.toFunctor ≅ H.toFunctor := NatIso.ofComponents (e.iso Z) (e.naturality Z)
  have h : IsModuleNatTrans C t.hom := by
    intro X m
    change (centralActionIso Z X m).inv ≫ (e.iso Z (X ⊙ₗ m)).hom =
      X ⊴ₗ (e.iso Z m).hom ≫ μₗ (MonoidalRightAction.actionRight M.carrier (F.obj Z).1.unmop) X m
    rw [e.left, Iso.inv_hom_id_assoc]
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk t h (h.inv t))).mop

/-- Commutation with the right action supplies the half-braiding square.
Testing on translations suffices because `R` is essentially surjective. -/
def centerIso (Z : Center C) : (J).obj Z ≅ (K).obj (F.obj Z) := by
  let f := (dualIso M e Z).hom
  refine Center.isoMk (X := (J).obj Z) (Y := (K).obj (F.obj Z))
    ⟨f, RelativeCenter.comm_of_image R f (fun Y => ?_)⟩
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (right_square M Z (F.obj Z) f Y m).trans (e.right Z Y m)

/-- The translated comparisons assemble into a natural isomorphism
`J ≅ F ⋙ Z(R)`. -/
def toCenter : J ≅ F ⋙ K :=
  NatIso.ofComponents (centerIso M e) (by
    intro Z W f
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact e.naturality_center f m)

instance : (toCenter M e).hom.IsMonoidal :=
  isMonoidal_of_tensor _ fun Z W => (tensor_iff M _ Z W).mpr (e.tensor Z W)

include e in
/-- On an invertible bimodule, a coherent family of translation isomorphisms
determines the functor on centers uniquely up to monoidal natural isomorphism. -/
theorem unique {G : Center C ⥤ Center Dᴹᵒᵖ} [G.Monoidal]
    (d : CentralTranslationComparison M.carrier G) :
    ∃ v : F ≅ G, v.hom.IsMonoidal := by
  let i := (toCenter M e).symm ≪≫ toCenter M d
  let : i.hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal ((toCenter M e).inv ≫ (toCenter M d).hom))
  exact monoidalIso_of_whiskerRight F G (K) i

end ToCenter

end CatLib.CentralTranslationComparison
