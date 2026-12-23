/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:44:37 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.ActionTest
public import CatLib.TensorCategory.ExactSequence.Centrality.KernelProduct
public import CatLib.HopfAlgebra.Functions.Characters

/-! # Equivariantization criteria for tensor functors over arbitrary fields -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Limits MonoidalCategory Category RelativeCenter
open IsSumOfTensorUnits TensorExactSequence
open scoped Bimonad
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u

section
variable (k : Type*) [Field k] {D : Type*} [Category* D] [TensorCategory k D]
    {G : Type*} [Finite G] {X : D}
    (v : G → (𝟙_ D ⟶ X)) [IsIso (biproduct.desc (f := fun _ : G => 𝟙_ D) v)]

/-- Read a covector at the columns of a decomposition into units. -/
def readColumns : (X ⟶ 𝟙_ D) ≃ₗ[k] (G → k) where
  toFun f g := scalar k (v g ≫ f)
  invFun x := inv (biproduct.desc (f := fun _ : G => 𝟙_ D) v) ≫
    biproduct.desc (f := fun _ : G => 𝟙_ D) (fun g => (scalar k).symm (x g))
  left_inv f := by
    apply (cancel_epi (biproduct.desc (f := fun _ : G => 𝟙_ D) v)).mp
    rw [IsIso.hom_inv_id_assoc]
    apply biproduct.hom_ext'
    intro g
    rw [biproduct.ι_desc,biproduct.ι_desc_assoc,LinearEquiv.symm_apply_apply]
  right_inv x := by
    funext g
    dsimp only
    rw [← biproduct.ι_desc (f := fun _ : G => 𝟙_ D) v g]
    rw [assoc,IsIso.hom_inv_id_assoc,biproduct.ι_desc,LinearEquiv.apply_symm_apply]
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

end
variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R L : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
    {G : Type} [Group G] [Finite G]

local notation "Φ" => kernelCoordinates
local notation "U" => 𝟙_ D

open scoped FiniteFunctions

/-- Evaluation at the translates of the universal vector identifies the full
kernel bialgebra with functions on the given acting group. -/
theorem Equivariantization.coordinates (h : Equivariantization k F G)
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    Nonempty ((kernelHopf k a n d).val ≃ₐc[k] (G → k)) := by
  let := a.leftAdjointOplaxMonoidal
  obtain ⟨v,i,one,mul,w⟩ := h.columns k a
  let e := (Φ k a n d).trans (@readColumns k _ D _ _ G _ (F.obj (L.obj (𝟙_ D))) v i)
  have m (x y) : e (x * y) = e x * e y := by
    funext g
    change scalar k (v g ≫ Φ k a n d (x * y)) =
      scalar k (v g ≫ Φ k a n d x) * scalar k (v g ≫ Φ k a n d y)
    erw [kernelCoordinates_mul,reassoc_of% w g,tensorHom_comp_tensorHom_assoc]
    exact scalar_tensor k _ _
  let f := AlgEquiv.ofLinearEquiv e (by
    have t := m 1 (e.symm 1)
    rwa [one_mul,LinearEquiv.apply_symm_apply,mul_one,eq_comm] at t) m
  refine ⟨BialgEquiv.ofAlgEquiv f ?_ ?_⟩
  · refine AlgHom.ext fun x => ?_
    change readVector k a n d (v 1) x = Coalgebra.counit (R := k) x
    rw [one,readVector_unit]
  · refine AlgHom.ext fun x => ?_
    apply FiniteFunctions.tensor_ext
    intro g h
    let l := f.toLinearEquiv.toLinearMap
    let z := FiniteDual.pair (FiniteFunctions.ev k g) (FiniteFunctions.ev k h)
    change z (TensorProduct.map l l (Coalgebra.comul x)) =
      FiniteDual.pair _ _ (Coalgebra.comul (f x))
    rw [FiniteFunctions.comul_apply]
    change _ = readVector k a n d (v (g*h)) x
    rw [← mul,← readVector_product]
    generalize Coalgebra.comul (R := k) x = t
    induction t with
    | tmul b c => rfl
    | add u v hu hv => simp only [map_add, hu, hv]

theorem Equivariantization.functions (h : Equivariantization k F G)
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    Nonempty ((kernelHopf k a n d).val ≃ₐ[k] (G → k)) :=
  (h.coordinates k a n d).map BialgEquiv.toAlgEquiv

theorem Equivariantization.split (h : Equivariantization k F G)
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    IsSplitSemisimpleAlgebra k (kernelHopf k a n d).val := by
  let := Fintype.ofFinite G
  obtain ⟨e⟩ := h.functions k a n d
  exact .of_functions (e.trans (AlgEquiv.piCongrLeft' k (fun _ => k) (Fintype.equivFin G)))

/-- Corollary 4.25. A left adjoint suffices. -/
theorem equivariantization_criterion :
    letI := a.leftAdjointOplaxMonoidal
    (∃ (H : Type) (_ : Group H) (_ : Fintype H), Equivariantization k F H) ↔
      ∃ (d : DominantBySubobjects F) (n : IsNormalTensorFunctor F),
        Bimonad.Cocommutative a.toMonad ∧ IsSplitSemisimpleAlgebra k (kernelHopf k a n d).val := by
  let := a.leftAdjointOplaxMonoidal
  constructor
  · rintro ⟨H,gr,t,h⟩
    have d := h.dominant k
    have n := h.normal k a
    let r := (rightFromLeft a).2
    exact ⟨d,n,(crossing_iff_cocommutative k a r n).mp
      (trivial_crossing_of_swap k a r n (h.canSwap k)),h.split k a n d⟩
  · rintro ⟨d,n,c,s⟩
    exact of_split_semisimple k a n d s c

/-- Proposition 5.15, the test in terms of the induced central algebra.
Normality supplies exactness of the right adjoint. -/
theorem equivariantization_criterion_right (d : DominantBySubobjects F) :
    (∃ (H : Type) (_ : Group H) (_ : Fintype H), Equivariantization k F H) ↔
      ∃ n : IsNormalTensorFunctor F, tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F))) ∧
        IsSplitSemisimpleAlgebra k (kernelHopf k (leftFromRight b).2 n d).val := by
  let l := (leftFromRight b).2
  let := l.leftAdjointOplaxMonoidal
  rw [equivariantization_criterion k l]
  exact ⟨fun ⟨_,n,c,s⟩ => ⟨n,(crossing_iff_cocommutative k l b n).mpr c,s⟩,
    fun ⟨n,c,s⟩ => ⟨d,n,(crossing_iff_cocommutative k l b n).mp c,s⟩⟩

end CatLib.TensorFunctor
