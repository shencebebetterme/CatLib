/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:02:15 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Projective
public import CatLib.TensorCategory.Module.ActionEnd.Projection
public import CatLib.TensorCategory.Factorization.Regular

/-! # The projective center from integration of the adjoint algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

section
variable {C E : Type*} [Category* C] [Category* E] {L : C ⥤ E} {R : E ⥤ C}
    (b : L ⊣ R) (l : ∀ P, Projective P → Projective (L.obj P))
    (r : ∀ P, Projective P → Projective (R.obj P)) {A : C} {T : E}
    (e : ∀ X, (X ⟶ A) ≃ (L.obj X ⟶ T))
    (n : ∀ {X Y} (g : X ⟶ Y) (f : Y ⟶ A), e X (g ≫ f) = L.map g ≫ e Y f)

include b l r n in
/-- A representable family of adjunction bijections passes to stable morphisms. -/
theorem stable_iff {X : C} (f : X ⟶ A) :
    ThroughProjective (e X f) ↔ ThroughProjective f := by
  constructor
  · rintro ⟨P,hP,i,j,h⟩
    refine ⟨_, r P hP, b.homEquiv X P i, (e _).symm (b.counit.app P ≫ j), ?_⟩
    apply (e X).injective
    rw [n, Equiv.apply_symm_apply, ← assoc]
    exact (congrArg (· ≫ j) ((b.homEquiv X P).symm_apply_apply i)).trans h
  · rintro ⟨P,hP,i,j,rfl⟩
    exact ⟨_,l P hP,_,_,(n i j).symm⟩
end

attribute [local instance] regularLinearModuleCategory
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [FiniteTensorCategory k C]
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "L" => ActionEnd.action k C C
local notation "U" => 𝟙_ (RightExactLinearFunctor k C C)

/-- Linear form of the action of the adjoint algebra, valued in Rex. -/
def actionMap (X : C) : (X ⟶ A) ≃ₗ[k] ((L).obj X ⟶ U) := by
  let i : tensorRight (𝟙_ C) ≅ 𝟭 C := NatIso.ofComponents (fun X => ρ_ X)
    (fun f => rightUnitor_naturality f)
  let j : ((L).obj X ⟶ U) ≃ₗ[k] (tensorLeft X ⟶ 𝟭 C) :=
    { toFun f := f.hom
      invFun f := ObjectProperty.homMk f
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (CentralEnd.inductionHomEquiv k a X (𝟙_ C)).trans
    ((Linear.homCongr k (Iso.refl _) i).trans j.symm)

theorem actionMap_apply (X : C) (f : X ⟶ A) (Y : C) :
    (actionMap k a X f).hom.app Y = f ▷ Y ≫ adjointAction k a Y := by
  change (𝟙 _ ≫ _) ≫ (ρ_ Y).hom = _
  rw [id_comp]
  exact inductionHomEquiv_action k a X f Y

def actionUnit : U ≅ (L).obj (𝟙_ C) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun Y => (λ_ Y).symm)
    (fun f => leftUnitor_inv_naturality f))

def centralElements : (𝟙_ C ⟶ A) ≃ₗ[k] (U ⟶ U) :=
  (actionMap k a (𝟙_ C)).trans (Linear.homCongr k (actionUnit k (C := C)).symm (Iso.refl _))

theorem centralElements_apply (f : 𝟙_ C ⟶ A) (Y : C) :
    (centralElements k a f).hom.app Y = operate k a f Y := by
  change ((λ_ Y).inv ≫ (actionMap k a _ f).hom.app Y) ≫ 𝟙 _ = _
  rw [comp_id,actionMap_apply]
  rfl

variable [IsAlgClosed k] {D : C} (d : IsTensorInvertible D) (v : Normalization k a D)

include d in
/-- Shimizu, Theorem 5.7. Here projectivity on the left is in Rex(C). -/
theorem projective_center_iff (f : 𝟙_ C ⟶ A) :
    ThroughProjective (centralElements k a f) ↔
      ∃ b, b ≫ inclusion k a v.element A = f := by
  let t : TransitiveAction C C := FiniteFactorization.regular_transitive k
  have n {X Y : C} (g : X ⟶ Y) (j : Y ⟶ A) :
      actionMap k a X (g ≫ j) = (L).map g ≫ actionMap k a Y j := by
    apply ObjectProperty.hom_ext
    ext Z
    change _ = g ▷ Z ≫ (actionMap k a Y j).hom.app Z
    rw [actionMap_apply,actionMap_apply,comp_whiskerRight,assoc]
  have h := stable_iff (ActionEnd.adj k C C)
    (fun P hp => ActionEnd.projective_action k C C (split_of_isAlgClosed C k) (ModuleWeight.exact k t) P)
    (fun P hp => ActionEnd.projective_right k (ActionEnd.adj k C C) t P)
    (fun X => (actionMap k a X).toEquiv) n f
  rw [← through_iff k a d v, ← h]
  let e := actionUnit k (C := C)
  change ThroughProjective ((e.hom ≫ actionMap k a _ f) ≫ 𝟙 _) ↔ ThroughProjective (actionMap k a _ f)
  rw [comp_id]
  constructor
  · rintro ⟨P,hP,i,j,hij⟩
    exact ⟨_,hP,e.inv ≫ i,j,by rw [assoc,hij,Iso.inv_hom_id_assoc]⟩
  · rintro ⟨P,hP,i,j,hij⟩
    exact ⟨_,hP,e.hom ≫ i,j,by rw [assoc,hij]⟩

end CatLib.FusionCenter.Integrals
