/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:05:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransportComposition
public import CatLib.CategoryTheory.Monoidal.Polyad.Group

/-!
# The canonical tensor action on the graded center in arbitrary rank

The comparisons assembled from component tests obey both unit laws.
The resulting group polyad supplies the ordinary CatLib categorical
action. Its multiplication and unit respect the tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory Anchor
attribute [local instance] neutralMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000

variable {k : Type*} [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] {γ : SemisimpleGrading k C G}
local notation "R" => RelativeCenter (ObjectProperty.ι (component k γ 1))

namespace Crossing
variable (a : ∀ g, Anchor k γ g)

theorem isOver_one_comp {g : G} (b : Anchor k γ 1) (A : R) (c : Crossing γ g A) :
    (comp c (one c.pt) b).IsOver (congr (one_mul g).symm c) (𝟙 A) (𝟙 c.pt) :=
  isOver_of_tensor b fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor c (one c.pt) b W₁ W₂ h₁ h₂]
    simp only [pairE_hom, congr, c.tensor_left W₁ W₂ h₁ h₂, one, Iso.symm_hom]
    change _ ≫ 𝟙 c.pt.1 ▷ (W₁ ⊗ W₂) = (W₁ ⊗ W₂) ◁ 𝟙 A.1 ≫ _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    rfl

theorem isOver_oneIso (A : R) :
    (chosen a 1 A).IsOver (one A) (𝟙 A) ((oneIso a).hom.app A) :=
  isOver_lift (a 1) _ _ _

def product (g h : G) {l : G} (e : g * h = l) :
    family a h ⋙ family a g ≅ family a l := e ▸ compIso a g h

theorem product_hom (g h : G) {l : G} (e : g * h = l) (A : R) :
    (product a g h e).hom.app A = (compIso a g h).hom.app A ≫
      eqToHom (congrArg (fun m => (family a m).obj A) e) := by
  subst l
  exact (Category.comp_id _).symm

theorem left (g : G) (A : R) :
    (oneIso a).inv.app ((family a g).obj A) ≫ (product a 1 g (one_mul g)).hom.app A = 𝟙 _ := by
  have h1 := (IsOver.map_comp (a 1) (isOver_id (chosen a g A))
    (isOver_oneIso a ((family a g).obj A))).comp (isOver_one_comp (a 1) A (chosen a g A))
  have h2 := isOver_compObjIso a 1 g A
  have h3 := isOver_congr (one_mul g).symm (fun m => chosen a m A)
  have e := (h1.comp h3).unique (a (1 * g)) (by simp only [Category.id_comp]; exact h2)
  change _ = (compIso a 1 g).hom.app A at e
  erw [product_hom, ← e, Category.assoc (_ ≫ _), eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.comp_id, Iso.inv_hom_id_app]

theorem right (g : G) (A : R) :
    (family a g).map ((oneIso a).inv.app A) ≫ (product a g 1 (mul_one g)).hom.app A = 𝟙 _ := by
  have h1 := (IsOver.map_comp (a g) (isOver_oneIso a A)
    (isOver_map a g ((oneIso a).hom.app A))).comp (isOver_comp_one (a g) A (chosen a g A))
  have h2 := isOver_compObjIso a g 1 A
  have h3 := isOver_congr (mul_one g).symm (fun m => chosen a m A)
  have e := (h1.comp h3).unique (a (g * 1)) (by simp only [Category.id_comp]; exact h2)
  change _ = (compIso a g 1).hom.app A at e
  erw [product_hom, ← e, Category.assoc (_ ≫ _), eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.comp_id, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]

theorem assoc (g h l : G) {u v w : G} (p : g*h = u) (q : h*l = v)
    (r : g*v = w) (t : u*l = w) (A : R) :
    (family a g).map ((product a h l q).hom.app A) ≫ (product a g v r).hom.app A =
      (product a g h p).hom.app ((family a l).obj A) ≫ (product a u l t).hom.app A := by
  subst u v w
  rw [product_hom _ g (h*l)]
  exact (compIso_assoc a g h l A).symm

def polyad : Polyad (fun _ : SingleObj G => R) where
  F g := family a g
  unit _ := (oneIso a).inv
  mul g h _ e := (product a g h e).hom
  left := left a
  right := right a
  assoc := assoc a

theorem actionType : (polyad a).ActionType := by
  constructor
  · intro i X
    exact inferInstanceAs (IsIso ((oneIso a).inv.app X))
  · intro i j l g h m e X
    exact inferInstanceAs (IsIso ((product a g h e).hom.app X))

/-- The coherent action obtained by splitting the homogeneous tests. -/
@[instance_reducible] def action : CategoricalGroupAction G R :=
  (actionType a).action


theorem oneIso_monoidal :
    letI := monoidal a 1
    (oneIso a).hom.IsMonoidal := by
  let := monoidal a 1
  constructor
  · have h := (isOver_εIso a 1).comp (isOver_oneIso a (𝟙_ R))
    simp only [Category.id_comp] at h
    apply h.unique (a 1)
    intro W hW
    change (unitE W).hom ≫ 𝟙 _ ▷ W = W ◁ 𝟙 _ ≫ _
    rw [id_whiskerRight, Category.comp_id, whiskerLeft_id, Category.id_comp]
    rfl
  · intro A B
    have left := (isOver_μIso a 1 A B).comp (isOver_oneIso a (A ⊗ B))
    have right := (isOver_oneIso a A).tensor (isOver_oneIso a B)
    simp only [Category.id_comp] at left
    simp only [id_tensorHom_id] at right
    have eq : ((one A).tensor (one B)).IsOver (one (A ⊗ B)) (𝟙 _) (𝟙 _) := by
      intro W hW
      change (tensorE (swap A W hW).symm (swap B W hW).symm).hom ≫ 𝟙 _ ▷ W =
        W ◁ 𝟙 _ ≫ (swap (A ⊗ B) W hW).inv
      rw [id_whiskerRight, Category.comp_id, whiskerLeft_id, Category.id_comp, tensor_inv]
      rfl
    have t := right.comp eq
    simp only [Category.id_comp] at t
    exact left.unique (a 1) t

theorem action_one :
    letI := action a
    CategoricalGroupAction.oneIso G R = oneIso a := by
  let := action a
  have e : (CategoricalGroupAction.oneIso G R).symm = (oneIso a).symm := Iso.ext rfl
  exact congrArg Iso.symm e

/-- Strong tensor structure and linearity on the actual CatLib action. -/
@[instance_reducible] def tensorAction :
    letI := action a
    TensorGroupAction k G R := by
  letI := action a
  exact {
    monoidal := monoidal a
    linear := fun g => inferInstanceAs ((functor (a g)).Linear k)
    mul_monoidal := compIso_monoidal a
    one_monoidal := by
      erw [action_one a]
      exact oneIso_monoidal a }

end Crossing
end CatLib.SemisimpleGrading
