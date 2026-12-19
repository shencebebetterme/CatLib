/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:43:17 +08:00
-/
module

public import CatLib.TensorCategory.ScalarEquivalence
public import CatLib.CategoryTheory.BifunctorSubstitution

/-! # Scalar kernels of right exact linear functors -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits MonoidalCategory Opposite
open scoped Classical CategoryTheory.Prod
set_option maxHeartbeats 650000
universe v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
variable {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
open BifunctorSubstitution
set_option backward.isDefEq.respectTransparency false

variable (C) in
/-- The two-variable scalar kernel. -/
def kernelPair : C × C ⥤ ModuleCat.{v} k := tensor C ⋙ probe k (𝟙_ C)

variable (C) in
def familyIso : scalar k C ≅ family (kernelPair k C) :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro b c f
    change (probe k (𝟙_ C)).map (f ▷ X) ≫ 𝟙 _ = 𝟙 _ ≫ (probe k (𝟙_ C)).map (f ⊗ₘ 𝟙 X)
    rw [Category.id_comp,Category.comp_id,tensorHom_id])) (by
      intro X Y f
      ext b : 2
      change (probe k (𝟙_ C)).map (b ◁ f) ≫ 𝟙 _ = 𝟙 _ ≫ (probe k (𝟙_ C)).map (𝟙 b ⊗ₘ f)
      rw [Category.id_comp,Category.comp_id,id_tensorHom])

variable [FiniteAbelianCategory k C]

instance family_full : (family (kernelPair k C)).Full := Functor.Full.of_iso (familyIso k C)

instance family_faithful : (family (kernelPair k C)).Faithful :=
  Functor.Faithful.of_iso (familyIso k C)

/-- Given a finite kernel on C × M, realize it by tensoring with F(m).
The representing functor F is again right exact and linear. -/
theorem of_kernel (V : C × M ⥤ ModuleCat.{v} k)
    (ex : rightExactBilinear k C M (ModuleCat.{v} k) V)
    (fin : ∀ b m, Module.Finite k (V.obj (b,m))) :
    ∃ F : RightExactLinearFunctor k M C,
      Nonempty ((substitute M (kernelPair k C)).obj F.obj ≅ V) := by
  obtain ⟨F,⟨e⟩⟩ := scalar_family k (family V) ex.1 (fun m b => fin b m)
  have rex : rightExactLinear k M C F := by
    apply scalar_reflects k F
    intro b
    exact rightExactLinear_of_iso (ex.2 b)
      (((flipFunctor _ _ _).mapIso e.symm).app b)
  exact ⟨⟨F,rex⟩,⟨isoOfFamily _ (Functor.isoWhiskerLeft F (familyIso k C).symm ≪≫ e)⟩⟩

omit [FiniteAbelianCategory k C] in
theorem kernel_exact (F : RightExactLinearFunctor k M C) :
    rightExactBilinear k C M (ModuleCat.{v} k) ((substitute M (kernelPair k C)).obj F.obj) := by
  constructor
  · intro m
    exact rightExactLinear_of_iso (scalar_right k (F.obj.obj m))
      ((familyIso k C).app _ ≪≫ (comparison (kernelPair k C) F.obj).app m)
  · intro b
    exact rightExactLinear_of_iso (rightExactLinear_comp k _ F.property (scalar_left k b))
      (((flipFunctor _ _ _).mapIso
        (Functor.isoWhiskerLeft F.obj (familyIso k C) ≪≫ comparison (kernelPair k C) F.obj)).app b)
end CatLib.FiniteVectorDual
