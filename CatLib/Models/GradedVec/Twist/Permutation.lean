/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:26:01 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Reindex
public import CatLib.Models.GradedVec.Twist.Gauge
import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Strict products of regradings preserving a pointed associator

We use the usual regrading tensorators. When the pulled-back cocycle
equals the original cocycle, they act on one category and compose by
literal equality of the underlying functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.Permutation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal GradedVec
open scoped CatLib.GradedVec.Convolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k H : Type u} [Field k] [Group H] {ω η : H → H → H → kˣ} (hω : IsAssociatorCocycle ω)
local notation "V" => TwistedGradedVec ω hω
variable (hη : IsAssociatorCocycle η)

def pull (p : MulAut H) : V ⥤ TwistedGradedVec η hη := (reindex p.toEquiv).functor

instance pullLinear (p : MulAut H) : (pull hω hη p).Linear k :=
  reindexLinear p.toEquiv

/-- A degree permutation preserving the cocycle on the nose uses the
unscaled tensorator. -/
theorem monoidal (p : MulAut H) (inv : ∀ a b c, ω (p a) (p b) (p c) = η a b c) :
    ∃ _ : (pull hω hη p).Monoidal, ∀ X Y : V,
      (μ (pull hω hη p) X Y).hom = reindexTensorHom p X.obj Y.obj := by
  have eq : η = fun a b c => ω (p.toMonoidHom a) (p.toMonoidHom b) (p.toMonoidHom c) :=
    funext fun a => funext fun b => funext fun c => (inv a b c).symm
  subst η
  exact ⟨regradeMonoidal p hω,fun _ _ => rfl⟩

abbrev permute (p : MulAut H) : V ⥤ V := pull hω hω p

theorem line_iso (p : MulAut H) (a : H) :
    Nonempty ((permute hω p).obj (line k (p a)) ≅ line k a) :=
  ⟨regradeLine p hω a⟩

theorem obj_id (X : V) : (permute hω 1).obj X = X := by
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.ext (fun i => ?_) ?_
  · rfl
  rintro ⟨i⟩ ⟨j⟩ f
  obtain rfl : i = j := Discrete.eq_of_hom f
  rw [Subsingleton.elim f (𝟙 _)]
  simp

theorem identity : permute hω 1 = 𝟭 V := by
  refine CategoryTheory.Functor.ext (fun X => obj_id hω X) ?_
  intro X Y f
  apply ObjectProperty.hom_ext (GradedVec.IsFinite k H)
  apply NatTrans.ext
  funext ⟨a⟩
  change f.hom.app ⟨a⟩ = (eqToHom (obj_id hω X)).hom.app ⟨a⟩ ≫ f.hom.app ⟨a⟩ ≫
    (eqToHom (obj_id hω Y).symm).hom.app ⟨a⟩
  rw [ObjectProperty.eqToHom_hom,ObjectProperty.eqToHom_hom,eqToHom_app,eqToHom_app]
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  simp

theorem comp (p q : MulAut H) :
    permute hω p ⋙ permute hω q = permute hω (p*q) := rfl

theorem comp_monoidal (p q r : MulAut H) (e : p*q = r)
    [mp : (permute hω p).Monoidal] [mq : (permute hω q).Monoidal] [mr : (permute hω r).Monoidal]
    (tp : ∀ X Y, (μ (permute hω p) X Y).hom = reindexTensorHom p X.obj Y.obj)
    (tq : ∀ X Y, (μ (permute hω q) X Y).hom = reindexTensorHom q X.obj Y.obj)
    (tr : ∀ X Y, (μ (permute hω r) X Y).hom = reindexTensorHom r X.obj Y.obj)
    (d : permute hω p ⋙ permute hω q = permute hω r) : (eqToHom d).IsMonoidal := by
  subst r
  apply isMonoidal_of_tensor
  intro X Y
  let F := permute hω p
  let J := permute hω q
  change μ (F ⋙ J) X Y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (permute hω (p*q)) X Y
  rw [Category.comp_id,id_tensorHom_id,Category.id_comp,comp_μ]
  apply ObjectProperty.hom_ext (GradedVec.IsFinite k H)
  apply homogeneousTensor_ext
  intro a b v w
  change (μ (permute hω p) X Y).hom.app ⟨q (a*b)⟩
    ((μ (permute hω q) (F.obj X) (F.obj Y)).hom.app ⟨a*b⟩ (pureTensor _ _ rfl v w)) =
    (μ (permute hω (p*q)) X Y).hom.app ⟨a*b⟩ (pureTensor _ _ rfl v w)
  rw [tp,tq,tr]
  erw [reindexTensorHom_pure,reindexTensorHom_pure,reindexTensorHom_pure]

end CatLib.TwistedGradedVec.Permutation
