/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:47:19 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Multiplication
public import CatLib.TensorCategory.ExactSequence.Centrality.Characters

/-! # Right adjoint coordinates on the induced Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory Category TensorFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
local notation "U" => 𝟙_ D
local notation "A" => Mon.X (inducedUnitAlgebra b)
local notation "e" => b.counit.app (U)
local notation "J" => i ⋙ F

/-- The same coefficient can be read by transposing the row to the
right adjoint, instead of transposing the column to the left adjoint. -/
def rightCoordinates : (s.induced k).val ≃ₗ[k] ((U) ⟶ F.obj (R.obj (U))) := by
  let := a.isLeftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  let := L.additive_of_preservesBinaryBiproducts
  let := linear_of_right_adjoint k a
  exact (s.inducedHom k a).trans ((LinearAdjunction.homEquiv k b _ _).symm.trans
    (LinearAdjunction.homEquiv k a _ _).symm)

theorem right_entry (X : B) (f : F.obj (i.obj X) ⟶ U) (x : U ⟶ F.obj (i.obj X)) :
    s.rightCoordinates k a b (s.entry k X f x) = x ≫ F.map (b.homEquiv _ _ f) := by
  change a.homEquiv _ _ (b.homEquiv _ _ (s.inducedHom k a (s.entry k X f x))) = _
  rw [entry_value,b.homEquiv_naturality_left,a.homEquiv_naturality_right,Equiv.apply_symm_apply]

include a in
theorem right_surjective (z : (s.induced k).val) :
    ∃ (X : B) (f : F.obj (i.obj X) ⟶ U) (x : U ⟶ F.obj (i.obj X)), z = s.entry k X f x := by
  obtain ⟨f,rfl⟩ := (s.inducedHom k a).symm.surjective z
  rw [entry_regular]
  exact ⟨_,_,_,rfl⟩

theorem right_one :
    s.rightCoordinates k a b 1 = ε F ≫ F.map (MonObj.one (X := A)) := by
  rw [entry_one,right_entry,comp_ε,comp_η,assoc,← F.map_comp]
  congr 2
  apply (b.homEquiv _ _).symm.injective
  rw [← b.homEquiv_naturality_left,Equiv.symm_apply_apply,← assoc,← F.map_comp,ε_η,F.map_id,id_comp]
  exact (one_counit b).symm

theorem right_mul (x y : (s.induced k).val) :
    s.rightCoordinates k a b (x * y) =
      (λ_ (U)).inv ≫ (s.rightCoordinates k a b x ⊗ₘ s.rightCoordinates k a b y) ≫
        μ F (R.obj (U)) (R.obj (U)) ≫ F.map (MonObj.mul (X := A)) := by
  obtain ⟨X,f,v,rfl⟩ := s.right_surjective k a x
  obtain ⟨Y,g,w,rfl⟩ := s.right_surjective k a y
  erw [entry_product,right_entry,right_entry,right_entry,comp_μ,comp_δ,
    ← tensorHom_comp_tensorHom_assoc,assoc,assoc,assoc,assoc,← F.map_comp,μ_natural_assoc,
    ← F.map_comp]
  congr 4
  apply (b.homEquiv _ _).symm.injective
  rw [← b.homEquiv_naturality_left,Equiv.symm_apply_apply,← assoc,← F.map_comp,
    μ_δ,F.map_id,id_comp]
  change _ = F.map (_ ≫ _) ≫ e
  rw [F.map_comp,assoc,mul_counit,← δ_natural_assoc,tensorHom_comp_tensorHom_assoc,unitors_equal]
  have t {Z} (l : F.obj Z ⟶ U) : F.map (b.homEquiv _ _ l) ≫ e = l :=
    (b.homEquiv _ _).symm_apply_apply _
  rw [t,t]

end CatLib.TensorExactSequence
