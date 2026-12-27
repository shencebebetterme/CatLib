/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:12:35 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepLinear
public import CatLib.TensorCategory.ExactSequence.Centrality.Trivial

/-! # Recovering representations from equivariant objects over trivial objects -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type*} [Category* C]
    [TensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

variable (k) in
/-- Translation on the underlying morphisms of two equivariant objects. -/
def homAction (X Y : EquivariantObject G C) : Representation k G (X.obj ⟶ Y.obj) where
  toFun g := {
    toFun := translate g X Y
    map_add' := by intros; simp only [translate,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]
    map_smul' := by intros; simp only [translate,Functor.map_smul,Linear.smul_comp,Linear.comp_smul,RingHom.id_apply] }
  map_one' := LinearMap.ext (translate_one X Y)
  map_mul' g h := LinearMap.ext (translate_mul g h X Y)

variable (k) in
/-- Present the translation representation in the universe of the field,
independently of the universe of the Hom spaces. -/
theorem exists_homRepresentation (X Y : EquivariantObject G C) :
    ∃ (V : FDRep k G) (e : V ≃ₗ[k] (X.obj ⟶ Y.obj)),
      ∀ (g : G) (v : V), translate g X Y (e v) = e (V.ρ g v) := by
  let e := (Module.finBasis k (X.obj ⟶ Y.obj)).equivFun
  let ρ := (e.conjAlgEquiv k).toAlgHom.toMonoidHom.comp (homAction k X Y)
  refine ⟨FDRep.of ρ, e.symm, fun g v => ?_⟩
  exact (e.symm_apply_apply _).symm

namespace RepFrame
variable {K : FDRep k G ⥤ Center (EquivariantObject G C)} [K.Monoidal] (a : RepFrame K)
local notation "E" => EquivariantObject G C
local notation "I" => 𝟙_ (E)
local notation "L" => K ⋙ Center.forget (E)

include a in
theorem essImage_iff (X : E) : (L).essImage X ↔ IsSumOfTensorUnits X.obj := by
  constructor
  · rintro ⟨V,⟨e⟩⟩
    exact (a.isSumOfTensorUnits V).iso ((forget G C).mapIso e)
  intro t
  obtain ⟨V,h,act⟩ := exists_homRepresentation k (I) X
  let b := Module.finBasis k V
  let p : (K.obj V).1.obj ⟶ X.obj := ∑ j, a.π V (b.coord j) ≫ h (b j)
  have col (v : V) : a.ι V v ≫ p = h v := by
    unfold p
    rw [Preadditive.comp_sum]
    simp only [← Category.assoc,a.pair,Linear.smul_comp,Category.id_comp]
    have hs := congrArg h (b.sum_repr v)
    simp only [map_sum, map_smul] at hs
    exact hs
  have fixed (g : G) : translate g (K.obj V).1 X p = p := by
    apply a.hom_ext V
    intro v
    obtain ⟨w,rfl⟩ := (Representation.apply_bijective V.ρ g).surjective v
    rw [← a.action,← translate_comp g (I) (K.obj V).1 X,col,a.action,col]
    exact act g w
  have iso : IsIso p := by
    apply IsSumOfTensorUnits.isIso_of_vectors (a.isSumOfTensorUnits V) t
    let e := a.vectorEquiv (IsTensorCategory.unit_scalars (k := k) (C := C)) V
    have m : (fun v : 𝟙_ C ⟶ (K.obj V).1.obj => v ≫ p) = e.symm.trans h := by
      funext v
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      exact col w
    rw [m]
    exact (e.symm.trans h).bijective
  exact ⟨V,⟨isoMk (asIso p) fun g => (invariant_iff g _ _ _).mp (fixed g)⟩⟩

end RepFrame
end CatLib.EquivariantObject
