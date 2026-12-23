/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:22:59 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import CatLib.TensorCategory.ExactSequence.Centrality.Transport

/-! # The finite group criterion up to equivalence of tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace TensorFunctor

open RelativeCenter
open scoped CentralMonObj
universe v u
section
variable (k : Type*) [Field k] {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R L : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
    {G : Type} [Group G]

omit [IsTensorFunctor k F] in
include a in
theorem trivial_crossing_of_swap (n : IsNormalTensorFunctor F) (s : CanSwap F) :
    tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F))) := by
  let Z := rightObj b (𝟙_ (RelativeCenter F))
  have v := (IsNormalTensorFunctor.iff_right k a b).mp n
  apply (trivial_iff k (P := (push F).obj Z) v).mpr
  intro p
  refine ⟨⟨p,fun Y => ?_⟩,rfl⟩
  change F.obj (R.obj (𝟙_ D)) ⟶ 𝟙_ D at p
  obtain ⟨f,h⟩ := s _ Y v
  have eq : f = (Z.2.β Y).hom := by
    apply right_ext b (𝟙_ (RelativeCenter F))
    apply (cancel_mono (ρ_ (F.obj Y)).hom).mp
    change (_ ≫ _ ≫ _ ≫ _ ◁ b.counit.app (𝟙_ D)) ≫ _ =
      (_ ≫ _ ≫ _ ≫ _ ◁ b.counit.app (𝟙_ D)) ≫ _
    simp only [assoc]
    erw [cross_unit_counit_assoc b,μ_δ_assoc,Iso.inv_hom_id,comp_id]
    simpa only [assoc] using! h (b.counit.app (𝟙_ D))
  subst f
  change p ▷ F.obj Y ≫ (λ_ _).hom ≫ (ρ_ _).inv =
    (μ F _ _ ≫ F.map (Z.2.β Y).hom ≫ δ F _ _) ≫ F.obj Y ◁ p
  rw [← assoc,← h]
  simp only [assoc,Iso.hom_inv_id,comp_id]
  rfl

/-- Equivalence of arrows from C → D to the forgetful functor Eᴳ → E.
Both equivalences are linear and strong monoidal. -/
def Equivariantization (F : C ⥤ D) [F.Monoidal] (G : Type) [Group G] : Prop :=
  ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : TensorCategory k E)
    (_ : CategoricalGroupAction G E) (_ : TensorGroupAction k G E)
    (J : C ⥤ EquivariantObject G E) (K : D ⥤ E)
    (_ : J.Monoidal) (_ : K.Monoidal),
    J.IsEquivalence ∧ J.Linear k ∧ K.IsEquivalence ∧ K.Linear k ∧
    ∃ p : J ⋙ EquivariantObject.forget G E ≅ F ⋙ K, p.hom.IsMonoidal

omit [F.Additive] [IsTensorFunctor k F] in
theorem Equivariantization.canSwap (h : Equivariantization k F G) : CanSwap F := by
  obtain ⟨E,cat,tens,act,lin,J,K,j,l,ej,lj,ek,lk,p,hp⟩ := h
  let := K.additive_of_preserves_binary_products
  apply CanSwap.reflect K
  let : p.symm.hom.IsMonoidal := inferInstanceAs p.inv.IsMonoidal
  apply CanSwap.of_iso p.symm
  apply CanSwap.pre J
  intro X Y t
  obtain ⟨f,w⟩ := Equivariant.swap k X Y t
  refine ⟨f,?_⟩
  change Swaps (V := X.obj) (Y := Y.obj) (𝟙 _ ≫ f.hom ≫ 𝟙 _)
  rwa [id_comp,comp_id]

open GaloisAlgebra
local notation "B" => inducedUnitAlgebra b
local notation "A" => Mon.X (B)

include b in
theorem equivariantization_of_realized [Finite G] (d : DominantBySubobjects F)
    (h : Realized k b (G := G)) : Equivariantization k F G := by
  obtain ⟨t,c,_,gal,s⟩ := h
  let := (DominantBySubobjects.iff_right k b).mp d
  let := perfect_of_separable k b (GaloisAlgebra.separable (B) t)
  let := moduleCategory k b
  let := GaloisAlgebra.action (B) t
  let := tensorAction k (B) t
  obtain ⟨m,l,eK,lK,eJ,lJ,p,hp⟩ := s
  exact ⟨RightModules (A),inferInstance,moduleCategory k b,GaloisAlgebra.action (B) t,
    tensorAction k (B) t,GaloisAlgebra.comparison (B) t,modules b,l,m,eJ,lJ,eK,lK,p,hp⟩


open EquivariantObject
omit [F.Additive] [IsTensorFunctor k F] in
include a b in
/-- For a finite group the two adjoints of an equivariantization coincide. -/
theorem Equivariantization.adjoints [Finite G] (h : Equivariantization k F G) :
    Nonempty (L ≅ R) := by
  obtain ⟨E,cat,tens,act,lin,J,K,j,l,ej,lj,ek,lk,p,hp⟩ := h
  let e := J.asEquivalence
  let u := K.asEquivalence
  let q : (J ⋙ EquivariantObject.forget G E) ⋙ u.inverse ≅ F :=
    Functor.isoWhiskerRight p u.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F u.unitIso.symm ≪≫ F.rightUnitor
  let l' := (u.toAdjunction.comp ((inductionAdjunction G E).comp e.symm.toAdjunction)).ofNatIsoRight q
  let r' := ((e.toAdjunction.comp (coinductionAdjunction G E)).comp u.symm.toAdjunction).ofNatIsoLeft q
  exact ⟨a.leftAdjointUniq l' ≪≫ r'.rightAdjointUniq b⟩

end

variable (k : Type*) [Field k] {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R L : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
    {G : Type} [Group G]


include a in
theorem central_of_swap (n : IsNormalTensorFunctor F) (s : CanSwap F) : Central k b :=
  (central_iff k a b n).mpr ((normal_push_iff k a b).mpr (trivial_crossing_of_swap k a b n s))

include a in
theorem central_of_equivariantization (n : IsNormalTensorFunctor F)
    (h : Equivariantization k F G) : Central k b :=
  central_of_swap k a b n (h.canSwap k)

variable [IsAlgClosed k] [CharZero k]

include a in
/-- The finite group form of Theorem 3.5, combined with Theorem 3.6. -/
theorem central_iff_equivariantization (n : IsNormalTensorFunctor F)
    (d : DominantBySubobjects F) :
    Central k b ↔ ∃ (H : Type) (_ : Group H) (_ : Fintype H), Equivariantization k F H := by
  constructor
  · intro c
    obtain ⟨H,gr,fin,h⟩ := (recognition k b a n d).mp c
    exact ⟨H,gr,fin,equivariantization_of_realized k b d h⟩
  · rintro ⟨H,gr,fin,h⟩
    exact central_of_equivariantization k a b n h

open scoped Bimonad
include b in
theorem equivariantization_iff (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    letI := a.leftAdjointOplaxMonoidal
    (∃ (H : Type) (_ : Group H) (_ : Fintype H), Equivariantization k F H) ↔
      PreservesFiniteLimits a.toMonad.toFunctor ∧ PreservesFiniteColimits a.toMonad.toFunctor ∧
      Bimonad.Cocommutative a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  have e := (central_iff_equivariantization k a b n d).symm.trans
    (central_iff_cocommutative k a b n)
  refine ⟨fun h => ⟨?_,?_,e.mp h⟩,fun h => e.mpr h.2.2⟩
  · obtain ⟨H,gr,fin,w⟩ := h
    obtain ⟨i⟩ := Equivariantization.adjoints k a b w
    let := (b.ofNatIsoRight i.symm).isRightAdjoint
    let := a.isRightAdjoint
    exact inferInstanceAs (PreservesFiniteLimits (L ⋙ F))
  · let := a.isLeftAdjoint
    let := b.isLeftAdjoint
    exact inferInstanceAs (PreservesFiniteColimits (L ⋙ F))

end TensorFunctor
end CatLib
