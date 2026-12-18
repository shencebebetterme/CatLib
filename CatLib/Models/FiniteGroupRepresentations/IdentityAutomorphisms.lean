/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:12:17 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.AdjointAction
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # The center of a finite group as tensor automorphisms of the identity on Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Category Limits
open scoped Classical FiniteGroupRepresentations
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G]
local notation "D" => FDRep k G

open TannakaDuality.FiniteGroup
variable (k)

def centralAction (a : Subgroup.center G) : 𝟭 D ≅ 𝟭 D :=
  NatIso.ofComponents (fun X => Action.mkIso (equivApp a.val X) fun g => by
    change operator X g ≫ operator X a.val = operator X a.val ≫ operator X g
    rw [← op_mul,← op_mul,(Subgroup.mem_center_iff.mp a.property g).symm])
    (fun f => Action.hom_ext _ _ (f.comm a.val).symm)

/-- The central action is monoidal and multiplicative. -/
def centerHom : Subgroup.center G →* TensorIdentityAut D where
  toFun a := ⟨Aut.of (centralAction k a),show (centralAction k a).hom.IsMonoidal from {
    unit := by
      change 𝟙 _ ≫ _ = 𝟙 _
      rw [id_comp]
      exact Action.hom_ext _ _ rfl
    tensor X Y := by
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      rw [id_comp,comp_id]
      exact Action.hom_ext _ _ rfl }⟩
  map_one' := TensorIdentityAut.ext fun X => Action.hom_ext _ _ (op_one X)
  map_mul' a b := TensorIdentityAut.ext fun X => Action.hom_ext _ _ (op_mul X a.val b.val)

variable [Finite G]

theorem operator_injective {a b : G}
    (h : ∀ X : D, operator X a = operator X b) : a = b := by
  let v := Pi.basisFun k G
  have e := LinearMap.congr_fun (congrArg (fun t => t.hom.hom) (h (functions k G))) (v 1)
  change leftRegular a (v 1) = leftRegular b (v 1) at e
  rw [leftRegular_basis,leftRegular_basis,mul_one,mul_one] at e
  exact v.injective e

/-- Forget equivariance to recover a group element by finite Tannaka duality. -/
theorem operator_of_identityAut (s : TensorIdentityAut D) :
    ∃ a : G, ∀ X : D, operator X a = (s.app X).hom := by
  let F := forget₂ D (FGModuleCat k)
  let t : Aut (TannakaDuality.FiniteGroup.forget k G) := Aut.of
    (LaxMonoidalFunctor.isoOfComponents (fun X => F.mapIso (asIso (s.app X)))
      (fun f => by
        change F.map f ≫ F.map (s.app _) = F.map (s.app _) ≫ F.map f
        rw [← F.map_comp,← F.map_comp,s.naturality])
      (by
        have h := (show s.val.asIso.hom.IsMonoidal from s.property).unit
        change 𝟙 _ ≫ s.app (𝟙_ D) = 𝟙 _ at h
        rw [id_comp] at h
        change 𝟙 _ ≫ F.map (s.app (𝟙_ D)) = 𝟙 _
        rw [id_comp,h,F.map_id])
      (fun X Y => by
        change 𝟙 _ ≫ F.map (s.app (X ⊗ Y)) = _ ≫ 𝟙 _
        rw [id_comp,comp_id,s.app_tensor]
        rfl))
  obtain ⟨a,ha⟩ := equivHom_surjective t
  exact ⟨a,fun X => congrArg (fun u => u.asIso.hom.hom.app X) ha⟩

variable (G) in
def centerEquivAut : Subgroup.center G ≃* TensorIdentityAut D := by
  apply MulEquiv.ofBijective (centerHom k)
  constructor
  · intro a b h
    exact Subtype.ext (operator_injective k fun X =>
      congrArg (fun t : TensorIdentityAut D => (t.app X).hom) h)
  · intro s
    obtain ⟨a,h⟩ := operator_of_identityAut k s
    have e : a ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      apply operator_injective k
      intro X
      rw [op_mul,op_mul,h]
      exact ((s.app X).comm g).symm
    exact ⟨⟨a,e⟩,TensorIdentityAut.ext fun X => Action.hom_ext _ _ (h X)⟩

end CatLib.FiniteGroupRepresentations
