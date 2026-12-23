/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:43:02 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.EquivariantVectors

/-! # The free coalgebra on the unit of an equivariantization -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor.Equivariantization
open CategoryTheory Limits MonoidalCategory Category EquivariantObject
open scoped Bimonad
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v

variable (k : Type*) [Field k] {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D} [F.Monoidal]
    {G : Type} [Group G] [Finite G] {L : D ⥤ C} (a : L ⊣ F)

theorem dominant (h : Equivariantization k F G) : DominantBySubobjects F := by
  obtain ⟨E,cat,tens,act,lin,J,K,j,l,ej,lj,ek,lk,p,hp⟩ := h
  intro Y
  let Z := (induction G E).obj (K.obj Y)
  let i : J.obj (J.objPreimage Z) ≅ Z := J.objObjPreimageIso Z
  let f := inductionι G (K.obj Y)
  have : Mono f := mono_of_mono_fac (inductionι_π G (K.obj Y))
  let g := f ≫ (forget G E).map i.inv ≫ p.hom.app _
  refine ⟨J.objPreimage Z, K.preimage g, K.mono_of_mono_map ?_⟩
  rw [Functor.map_preimage]
  unfold g
  infer_instance

local notation "P" => L.obj (𝟙_ D)
local notation "T" => a.toMonad

theorem columns (h : Equivariantization k F G) :
    letI := a.leftAdjointOplaxMonoidal
    ∃ v : G → (𝟙_ D ⟶ F.obj (P)),
      IsIso (biproduct.desc (f := fun _ : G => 𝟙_ D) v) ∧
      v 1 = a.unit.app (𝟙_ D) ∧
      (∀ g h, v g ≫ F.map ((a.homEquiv (𝟙_ D) (P)).symm (v h)) = v (g*h)) ∧
      ∀ g, v g ≫ (T).map (λ_ (𝟙_ D)).inv ≫ δ (T).toFunctor (𝟙_ D) (𝟙_ D) =
        (λ_ _).inv ≫ (v g ⊗ₘ v g) := by
  let := a.leftAdjointOplaxMonoidal
  obtain ⟨E,cat,tens,act,lin,J,K,j,l,ej,lj,ek,lk,p,hp⟩ := h
  refine ⟨column p a,column_iso p a,?_,?_,fun g => ?_⟩
  · apply (vectors p _).injective
    rw [column_map,translate_one]
  · intro g h
    apply (vectors p _).injective
    rw [natural,column_map,column_map,translate_mul]
    have e := column_map p a h
    rw [← e]
    let f := (a.homEquiv (𝟙_ D) (P)).symm (column p a h)
    have t : a.unit.app (𝟙_ D) ≫ F.map f = column p a h :=
      (a.homEquiv _ _).apply_symm_apply _
    conv_rhs => rw [← t,natural,translate_comp g _ (J.obj (P)),translate_hom]
  let x := a.unit.app (𝟙_ D)
  let f := (a.homEquiv (𝟙_ D) ((P) ⊗ (P))).symm ((λ_ _).inv ≫ (x ⊗ₘ x) ≫ μ F (P) (P))
  have t : F.map f ≫ δ F (P) (P) =
      (T).map (λ_ (𝟙_ D)).inv ≫ δ (T).toFunctor (𝟙_ D) (𝟙_ D) := by
    unfold f
    rw [a.homEquiv_naturality_left_symm,F.map_comp,assoc]
    rfl
  rw [← t,← assoc,diagonal p a g f (a.homEquiv _ _ |>.apply_symm_apply _),
    assoc,assoc,μ_δ,comp_id]

variable [F.Additive] [IsTensorFunctor k F]

include a in
theorem normal (h : Equivariantization k F G) : IsNormalTensorFunctor F := by
  let := TensorFunctor.colimits k (F := F)
  apply (IsNormalTensorFunctor.iff_left k a).mpr
  let := a.leftAdjointOplaxMonoidal
  obtain ⟨v,i,_⟩ := columns k a h
  exact (IsSumOfTensorUnits.sum (V := fun _ : G => 𝟙_ D)
    (fun _ => IsSumOfTensorUnits.unit)).iso (asIso (biproduct.desc v))

end CatLib.TensorFunctor.Equivariantization
