/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:47:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanceRestriction

/-! # The relative Deligne product of a free module with a left module -/

@[expose] public section
noncomputable section
namespace CatLib.FreeBalanced
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe v u
open scoped MonoidalLeftAction MonoidalRightAction
open MonoidalLeftAction DeligneTensorProduct
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C L M N : Type*} [Category* C] [Category* L]
    [Category* M] [Category* N] [MonoidalCategory C]
    [Abelian C] [Linear k C] [Abelian L] [Linear k L] [Abelian M] [Linear k M]
    [Abelian N] [Linear k N] [MonoidalRightAction C N] [MonoidalLeftAction C L]
    {I : M ⥤ N}
variable (h : Free.{v,u} k C I)
    {W : Type u} [Category.{v} W] [Abelian W] [Linear k W]

local notation "σ" => CategoryTheory.Prod.swap L M ⋙ I.prod (𝟭 L)
variable (t : ∀ X : C, rightExactLinear k N N (MonoidalRightAction.actionRight N X))

include h in
theorem rex_slice : rightExactLinear k M N I := by
  apply rightExactLinear_of_iso (h.prod.tensor.property.2 (𝟙_ C))
  refine NatIso.ofComponents (fun m => ρᵣ[C] (I.obj m)) ?_
  intro m n f
  change (I.map f ⊙ᵣₘ 𝟙 (𝟙_ C)) ≫ _ = _
  rw [MonoidalRightAction.actionHom_id,← MonoidalRightAction.actionUnitIso_hom_naturality]

variable (L W) in
def restrict : RightExactBalancedFunctor C N L W k ⥤ RightExactBilinearFunctor k L M W :=
  (rightExactBilinear k L M W).lift
    ((rightExactBalanced C N L W k).ι ⋙ BalancedBifunctor.forget ⋙
      (Functor.whiskeringLeft _ _ _).obj (σ)) fun B => by
    constructor
    · intro m
      change rightExactLinear k L W (Prod.sectL L m ⋙ (σ) ⋙ B.obj.toFunctor)
      have e : Prod.sectL L m ⋙ (σ) = Prod.sectR (I.obj m) L := by
        refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
        intro l r f
        ext <;> simp
        exact I.map_id m
      change rightExactLinear k L W ((Prod.sectL L m ⋙ (σ)) ⋙ B.obj.toFunctor)
      rw [e]
      exact B.property.2 _
    · intro l
      exact rightExactLinear_comp k W (F := I) (G := Prod.sectL N l ⋙ B.obj.toFunctor)
        (rex_slice h) (B.property.1 l)

variable (L W) in
theorem restrict_faithful : (restrict L h W).Faithful where
  map_injective {_ _} _ _ e := determined h fun l m =>
    NatTrans.congr_app (congrArg (fun b => b.hom) e) (l,m)

include t in
theorem restrict_full : (restrict L h W).Full where
  map_surjective {B D} f := by
    refine ⟨extendBalanced h (B := B) (D := D) f.hom t,?_⟩
    apply ObjectProperty.hom_ext
    ext ⟨l,m⟩
    exact extend_unit h (B := B) (D := D) f.hom l m

include h t in
/-- On a free right module the ordinary universal property on the unit slice
implies the balanced universal property on the entire product. -/
theorem universal (B : RightExactBalancedFunctor C N L W k)
    (V : DeligneTensorProduct.{v,u} k L M W) (e : V.tensor.obj ≅ (σ) ⋙ B.obj.toFunctor)
    (E : Type u) [Category.{v} E] [Abelian E] [Linear k E] :
    (relativeDeligneRestriction E k B).IsEquivalence := by
  let F := relativeDeligneRestriction E k B
  let G := restrict L h E
  have : (F ⋙ G).IsEquivalence := (V.change e).universal E
  have : G.Faithful := restrict_faithful L h E
  have : G.Full := restrict_full h t
  exact { faithful := CategoryTheory.Functor.Faithful.of_comp F G
          full := CategoryTheory.Functor.Full.of_comp_faithful F G
          essSurj := CategoryTheory.Functor.essSurj_of_comp_fully_faithful F G }

variable [LinearModuleCategory C L k] (V : DeligneTensorProduct.{v,u} k L M W)
local notation "R" => family h V.tensor
local notation "J" => V.tensor.obj

def atUnit (l : L) (m : M) : ((R).obj l).obj (I.obj m) ≅ (J).obj (l,m) :=
  ((R).obj l).mapIso (ρᵣ[C] (I.obj m)).symm ≪≫ cmp h V.tensor l (𝟙_ C) m ≪≫
    (J).mapIso ((λₗ[C] l).prod (Iso.refl m))

@[reassoc] theorem atUnit_app (l : L) (m : M) :
    ((R).obj l).map (ρᵣ[C] (I.obj m)).hom ≫ (atUnit h V l m).hom =
      (cmp h V.tensor l (𝟙_ C) m).hom ≫ (J).map ((λₗ[C] l).hom ×ₘ 𝟙 m) := by
  unfold atUnit
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
  rw [← ((R).obj l).map_comp_assoc,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

def unitIso : (σ) ⋙ pair h V.tensor ≅ (J) :=
  NatIso.ofComponents (fun p => atUnit h V p.1 p.2) (by
    rintro ⟨l,m⟩ ⟨r,n⟩ ⟨f,b⟩
    change (((R).obj l).map (I.map b) ≫ ((R).map f).app (I.obj n)) ≫
      (atUnit h V r n).hom = (atUnit h V l m).hom ≫ (J).map (f ×ₘ b)
    apply (cancel_epi (((R).obj l).map (ρᵣ[C] (I.obj m)).hom)).mp
    rw [Category.assoc,← ((R).obj l).map_comp_assoc,
      MonoidalRightAction.actionUnitIso_hom_naturality,CategoryTheory.Functor.map_comp,
      Category.assoc,((R).map f).naturality_assoc,atUnit_app,atUnit_app_assoc,
      cmp_param_assoc,← MonoidalRightAction.actionHom_id,cmp_map_assoc]
    simp only [← (J).map_comp]
    congr 2
    ext <;> simp)

def relative [RigidCategory C] :
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := N) (N := L) (P := W) k where
  tensor := tensor h V.tensor t
  universal := universal h t _ V (unitIso h V).symm

end CatLib.FreeBalanced
