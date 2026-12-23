/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:09:39 +08:00
-/
module

public import CatLib.CategoryTheory.MonadSections
public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.TensorCategory.ExactSequence.Monadicity
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Tensor

/-! # The characteristic obstruction to semisimplicity of the orbit monad -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category MonadAlgebras
set_option backward.isDefEq.respectTransparency false

/-- A monadic adjunction gives a semisimple monad exactly when each component
of its counit is split epic. No naturality of the splittings is imposed. -/
theorem MonadAlgebras.semisimple_iff_counit {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {L : D ⥤ C} (a : L ⊣ F) [(Monad.comparison a).IsEquivalence] :
    Semisimple a.toMonad ↔ ∀ X, IsSplitEpi (a.counit.app X) := by
  let J := Monad.comparison a
  constructor
  · intro h X
    apply (J.isSplitEpi_iff (a.counit.app X)).mp
    exact h (J.obj X)
  · intro h
    apply semisimple_iff_retract.mpr
    intro M
    let X := J.objPreimage M
    let := h X
    let r : Retract X (L.obj (F.obj X)) :=
      ⟨section_ (a.counit.app X), a.counit.app X, IsSplitEpi.id _⟩
    exact ⟨F.obj X,⟨(Retract.ofIso (J.objObjPreimageIso M).symm).trans (r.map J)⟩⟩

namespace EquivariantObject
open IsSumOfTensorUnits TensorExactSequence CategoricalGroupAction
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] (G : Type*) [Group G] [Fintype G]
    (C : Type*) [Category* C] [TensorCategory k C] [CategoricalGroupAction G C]
    [TensorGroupAction k G C]

local notation "I" => 𝟙_ (EquivariantObject G C)

/-- A section at the tensor unit already forces the group order to be invertible. -/
theorem order_ne_zero (h : IsSplitEpi ((inductionAdjunction G C).counit.app (I))) :
    (Fintype.card G : k) ≠ 0 := by
  let b := coinductionAdjunction G C
  obtain ⟨⟨f,hf⟩⟩ := h
  obtain ⟨g,rfl⟩ := (b.homEquiv (I) (𝟙_ C)).surjective f
  let t := scalar k g
  have eq : b.homEquiv (I) (𝟙_ C) g = t • inductionLift (Y := (I)) (𝟙 (𝟙_ C)) := by
    let e := (LinearAdjunction.homEquiv k b (I) (𝟙_ C)).symm
    have m : e g = t • e (𝟙 (𝟙_ C)) := by rw [← map_smul,scalar_smul]
    refine m.trans ?_
    change t • b.homEquiv (I) (𝟙_ C) (𝟙 (𝟙_ C)) = _
    simp only [b,coinductionAdjunction,Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [eq,Linear.smul_comp] at hf
  change t • (inductionLift (Y := (I)) (𝟙 _) ≫ inductionDesc (Y := (I)) (𝟙 _)) = 𝟙 _ at hf
  intro z
  rw [inductionLift_desc_id k,z,zero_smul,smul_zero] at hf
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  exact id_nonzero (𝟙_ C) (congrArg (forget G C).map hf.symm)

theorem semisimple_monad :
    Semisimple (inductionAdjunction G C).toMonad ↔ (Fintype.card G : k) ≠ 0 := by
  let := TensorFunctor.monadic (inductionAdjunction G C)
  rw [semisimple_iff_counit]
  refine ⟨fun h => order_ne_zero k G C (h _),fun h Y => ?_⟩
  let : NeZero (Fintype.card G : k) := ⟨h⟩
  let r := inductionRetract k Y
  exact ⟨⟨r.i,r.retract⟩⟩

end EquivariantObject
end CatLib
